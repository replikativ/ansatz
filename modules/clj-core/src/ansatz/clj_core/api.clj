;   Copyright (c) 2026 Christian Weilbach. All rights reserved.
;   The use and distribution terms for this software are covered by the
;   Eclipse Public License 1.0 (http://opensource.org/licenses/eclipse-1.0.php)
;   which can be found in the file epl-v10.html at the root of this distribution.
;   By using this software in any fashion, you are agreeing to be bound by
;   the terms of this license.
;   You must not remove this notice, or any other, from this software.

(ns ansatz.clj-core.api
  "Ask CljCore what a Clojure form does.

     (require '[ansatz.clj-core.api :as cc])
     (cc/run '(reduce + (map inc (range 10))))
     ;; => {:host :jvm112, :returns 55}
     (cc/on-all-hosts '(/ 1 0))
     ;; => {:jvm112 {:throws …}, …, :js {:returns ##Inf}, …}

   An answer is one of
     {:returns v}                     the form returns v (lazy results are realized, as a REPL
                                      prints them)
     {:throws {:message … :data …}}   the form throws
     {:no-claim cause :why \"…\"}       the model does not say: the host leaves it unspecified,
                                      or the model does not cover it yet (`cause` names the rule)
     {:outside cause :why \"…\"}        the form is outside the part of Clojure CljCore describes
     {:no-claim :hash/order …}        the result depends on the order of a hash set or map, which
                                      the hosts leave unspecified; :one-possible-answer shows the
                                      answer under insertion order
     {:compile-error \"…\"}             the host would refuse to compile the form
   always with :host. The model never guesses: when it answers, the answer is what that host
   does; otherwise it says why it does not answer.

   The first call loads Ansatz's Init library and installs CljCore (about two minutes); later
   calls take milliseconds to seconds."
  (:require [ansatz.core :as a]
            [ansatz.clj-core :as core]
            [ansatz.clj-core.causes :as causes]
            [ansatz.clj-core.eval :as ev]
            [ansatz.clj-core.front :as front]
            [clojure.string :as str]))

(def hosts
  "The host profiles, in order: each describes one Clojure implementation."
  (array-map :jvm112 "Clojure 1.12 on the JVM"
             :jvm113 "Clojure 1.13 (alpha) on the JVM"
             :bb "babashka (Clojure interpreted by SCI, compiled with GraalVM)"
             :js "ClojureScript"
             :nbb "nbb (ClojureScript interpreted by SCI on Node.js)"))

(def ^:private max-depth
  "The model's bound on evaluation nesting (D14), the same as the conformance harness's."
  1500)

(defonce ^:private sessions (atom {}))

(defn ready!
  "Load Ansatz's Init library (unless an environment is loaded) and install CljCore. Idempotent;
   `run` calls it."
  []
  (binding [a/*verbose* false]
    (when (nil? @a/ansatz-env) (a/load-init!))
    (when-not (ev/installed? ) (ev/install!)))
  :ready)

(defn- fresh-session
  "A session for `host` with the prelude loaded. The prelude is loaded once per host and Ansatz
   environment (a new environment, e.g. after `a/load-init!`, starts over); each call
   gets its own copy of the names it defines, so one form's definitions do not leak into the
   next."
  [host]
  (let [env-id (System/identityHashCode @a/ansatz-env)
        _ (when-not (= env-id (::env @sessions)) (reset! sessions {::env env-id}))
        s (or (get @sessions host)
              (let [s (ev/session host "user")] (swap! sessions assoc host s) s))]
    (update s :env (fn [env]
                     (reduce (fn [e k] (if (contains? e k) (update e k (fn [x] (atom @x))) e))
                             env [:interned :dynamic :consts :shadowed])))))

(defn- clj-name
  "The Clojure spelling of a primitive's model name: containsQ → contains?, exInfo → ex-info,
   merge2 → merge."
  [op]
  (-> op
      (str/replace #"\d+$" "")
      (str/replace #"Q$" "?")
      (str/replace #"Bang$" "!")
      (str/replace #"([a-z])([A-Z])" (fn [[_ a b]] (str a "-" (str/lower-case b))))))

(defn- why [k]
  (let [e (causes/entry k)]
    (cond-> {:why (if (= "prim" (namespace k))
                    (str "the model does not cover `" (clj-name (name k)) "` on these arguments")
                    (or (:text e) "no reason recorded"))}
      (:ref e) (assoc :see (:ref e)))))

(def ^:private unclaimable-cause
  {:unrealized-lazy-object :observe/unrealized :unrealized-iterate :observe/unrealized
   :unrealized-cycle :observe/unrealized :unbounded-range :observe/unrealized
   :unbounded-repeat :observe/unrealized :lazy-object-missing :observe/unrealized
   :hash-ordered-seq :hash/order :closure-called :observe/closure :multifn :multi/fn-class})

(defn- thrown
  "What a thrown term denotes: an ex-info's message and data, a built-in error's kind (the hosts'
   exception classes and messages differ and are not modelled), or (on js) any thrown value."
  [x]
  (if (and (= 8 (long (nth x 0))) (some? (nth x 1)))
    {:error (nth front/err-kinds (nth x 1))
     :note "a built-in error; the exception class and message are not modelled"}
    (let [o (ev/thrown-object x)]
      (if (instance? Throwable o)
        (cond-> {:message (ex-message o)} (ex-data o) (assoc :data (ex-data o)))
        {:value o}))))

(defn- answer [o]
  (try
    (cond
      (:rejected o) {:compile-error (str (:rejected o))}
      (:outside o) (merge {:outside (:cause o)} (why (:cause o)))
      (:no-claim o) (merge {:no-claim (:cause o)} (why (:cause o)))
      (:setup-failed o) {:setup-failed (answer (:setup-failed o))}
      (:result o)
      (let [res (:result o)
            r (ev/with-heap (:heap o) (if (= 1 (long (nth res 0)))
                                        {:thrown (thrown (nth res 1))}
                                        (ev/result-value res)))]
        (cond
          (contains? r :value) {:returns (:value r)}
          (contains? r :thrown) {:throws (:thrown r)}
          (:no-claim r) (merge {:no-claim (:cause r)} (why (:cause r)))
          (:exhausted r) (merge {:no-claim :resource/budget} (why :resource/budget)))))
    (catch clojure.lang.ExceptionInfo e
      (if-let [u (::ev/unclaimable (ex-data e))]
        (let [k (get unclaimable-cause u :observe/value)] (merge {:no-claim k} (why k)))
        (throw e)))))

(defn run
  "What `form` (quoted Clojure code) does on `host` (a key of `hosts`, default :jvm112).
   Options: :setup, forms evaluated first at top level (defs the form uses); :fuel, the budget of
   evaluation steps (default 50 million). Returns an answer map, see the namespace doc."
  [form & {:keys [host setup fuel] :or {host :jvm112 fuel ev/default-fuel}}]
  (when-not (contains? hosts host)
    (throw (ex-info (str "unknown host " host "; one of " (keys hosts)) {:host host})))
  (ready!)
  (binding [ev/*host* host
            ev/*max-depth* max-depth]
    (let [consulted (atom false)
          ;; the default order (insertion order), recording whether the run looked at it
          orc ((core/record-ctor "CljCore.Oracle")
               (fn [_] (reset! consulted true) 0)
               (fn [_] (reset! consulted true) 0))
          [o _] (ev/run-probe (assoc (fresh-session host) :orc orc)
                              {:setup (vec setup) :form form} :fuel fuel)
          a (answer o)]
      (assoc (if (and @consulted (or (contains? a :returns) (contains? a :throws)))
               ;; the run observed the order of a hash set or map: the hosts leave it
               ;; unspecified, so the answer is one of several; never claim it
               {:no-claim :hash/order
                :why "the result depends on the order of a hash set or map, which the hosts leave unspecified"
                :one-possible-answer a}
               a)
             :host host))))

(defn on-all-hosts
  "`run` on every host: a map host → answer, in the order of `hosts`."
  [form & opts]
  (into (array-map) (for [h (keys hosts)] [h (dissoc (apply run form :host h opts) :host)])))

(defn same-everywhere?
  "Do all hosts give the same answer for `form`? (A no-claim on any host counts as not known to
   be the same.)"
  [form & opts]
  (let [as (vals (apply on-all-hosts form opts))]
    (and (not-any? #(or (:no-claim %) (:outside %)) as)
         (apply = as))))

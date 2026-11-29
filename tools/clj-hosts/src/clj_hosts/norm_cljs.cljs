(ns clj-hosts.norm-cljs
  "The ClojureScript runner, run half: the generated namespace clj-hosts.scratch calls these
   while it loads (see clj-hosts.cljs-gen)."
  (:require [clj-hosts.norm :as norm]))

(def host (or (aget js/process.env "CLJ_HOSTS_HOST") "cljs"))

(defn run-probe! [id warnings thunk]
  (norm/emit! (try (merge {:id id :host host}
                          (update (norm/run-thunk thunk) :detail
                                  #(cond-> % (seq warnings) (assoc :warnings warnings))))
                   (catch :default e {:id id :host host :runner-error (str e)}))))

(defn rejected! [id message]
  (norm/emit! {:id id :host host :claim {:rejected true} :detail {:message message}}))

(defn done! []
  (norm/emit! {:done true :host host
               :version {:clojurescript *clojurescript-version* :node (.-version js/process)}}))

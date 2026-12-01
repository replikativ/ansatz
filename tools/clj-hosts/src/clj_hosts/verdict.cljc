(ns clj-hosts.verdict
  "The claim-level comparison rule of the CljCore model profiles with their hosts
   (modules/clj-core/doc/clj-core-design.md §7.2), shared by the bb report
   (clj-hosts.cljcore-compare) and the CljCore module's corpus gate (JVM).

   Per probe, against the host's claim h:
     agree      the model's claim equals h: under the default oracle, or under an oracle the
                runner's bounded search found (clj-hosts.cljcore-runner/search)
     outside    the form is not a CljCore program (the fragment boundary, D24)
     no-claim   the model claims nothing, or it rejects the form statically and the host is an
                SCI host (static rejection is a claim only for compiling hosts, D11)
     unresolved the run consulted the oracle and the search was cut off before finding h:
                neither agreement nor a bug (reported)
     host-bug   (H, probe) on the known-host-deviation list (empty so far)
     model-bug  anything else
   A host result that hit a resource limit (a stack overflow, out of memory) is outside the
   claim (D14): `host-claim` marks it {:resource-limit true}, and the verdict is no-claim.

   Every outside and no-claim verdict has a cause (`cause`, D23): the model's (the runner's
   :detail :cause, a key of ansatz.clj-core.causes/registry) or the comparison's own
   (`causes`). A verdict without one is unattributed, which `bb cljcore-compare` and the
   module's corpus gate reject.")

(def causes
  "The comparison's own no-claim causes (the model's are in ansatz.clj-core.causes)."
  {:resource/host {:class :no-claim :ref "D14" :text "the host run hit a resource limit (stack overflow, out of memory)"}
   :static/sci {:class :no-claim :ref "D11" :text "a static rejection on an SCI host (bb, nbb), which accepts it"}})

(defn resource-limit?
  "Did the host run hit a resource limit? `detail` is the host's result detail (:class
   :message)."
  [detail]
  (let [c (str (:class detail)) m (str (:message detail))]
    (boolean (or (re-find #"StackOverflowError|OutOfMemoryError" c)
                 (and (re-find #"RangeError" c) (re-find #"call stack" m))))))

(defn host-claim
  "The host's claim as the comparison reads it: {:resource-limit true} for a run that hit a
   resource limit, else the claim."
  [claim detail]
  (if (and claim (resource-limit? detail)) {:resource-limit true} claim))

(def profiles
  [{:profile "model-jvm112" :host "clj-1.12" :static-reject true}
   {:profile "model-jvm113" :host "clj-1.13" :static-reject true}
   {:profile "model-bb" :host "bb" :static-reject false}
   {:profile "model-js" :host "cljs" :static-reject true}
   {:profile "model-nbb" :host "nbb" :static-reject false}])

(def host-bugs
  "{[host probe-id] evidence}: known host deviations where a sibling host agrees with the model."
  {})

(defn verdict
  "The verdict of the model's claim `model` (nil: missing) against `host-claim` for probe `id`
   under profile p (an entry of `profiles`); `oracle` is the runner's :detail :oracle."
  [{:keys [static-reject host]} id model host-claim oracle]
  (cond
    (nil? model) :missing
    (:outside model) :outside
    (:no-claim model) :no-claim
    (nil? host-claim) :no-host
    (:resource-limit host-claim) :no-claim
    (= model host-claim) :agree
    (and (:rejected model) (not static-reject)) :no-claim
    (contains? host-bugs [host id]) :host-bug
    (and (:consulted oracle) (not (:complete oracle))) :unresolved
    :else :model-bug))

(defn cause
  "The cause of verdict v (:outside or :no-claim) for the model's claim and :detail and the
   host's claim: the model's own, or the comparison's (`causes`); nil when there is none."
  [v model detail host-claim]
  (when (#{:outside :no-claim} v)
    (cond
      (or (:outside model) (:no-claim model)) (:cause detail)
      (:resource-limit host-claim) :resource/host
      (:rejected model) :static/sci)))

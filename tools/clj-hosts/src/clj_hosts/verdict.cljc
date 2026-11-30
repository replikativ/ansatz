(ns clj-hosts.verdict
  "The claim-level comparison rule of the CljCore model profiles with their hosts
   (modules/clj-core/doc/clj-core-design.md §7.2), shared by the bb report
   (clj-hosts.cljcore-compare) and the CljCore module's corpus gate (JVM).

   Per probe, against the host's claim h:
     agree      the model's claim equals h: under the default oracle, or under an oracle the
                runner's bounded search found (clj-hosts.cljcore-runner/search)
     no-claim   the model claims nothing, or it rejects the form statically and the host is an
                SCI host (static rejection is a claim only for compiling hosts, D11)
     unresolved the run consulted the oracle and the search was cut off before finding h:
                neither agreement nor a bug (reported)
     host-bug   (H, probe) on the known-host-deviation list (empty so far)
     model-bug  anything else")

(def profiles
  [{:profile "model-jvm112" :host "clj-1.12" :static-reject true}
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
    (:no-claim model) :no-claim
    (nil? host-claim) :no-host
    (= model host-claim) :agree
    (and (:rejected model) (not static-reject)) :no-claim
    (contains? host-bugs [host id]) :host-bug
    (and (:consulted oracle) (not (:complete oracle))) :unresolved
    :else :model-bug))

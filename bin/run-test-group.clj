(ns ci.run-test-group
  "Run test namespaces in one JVM, one namespace at a time, and report each namespace's wall
   time and heap, so a CI group's memory can be attributed to the namespaces in it:

     NS-STATS <ns> ms=… peak-after-gc-mb=… live-after-mb=… live-decls=… full-gcs=…

   peak-after-gc-mb  most heap in use right after any GC while the namespace ran (G1 leaves
                     old-generation garbage until a mixed collection, so this bounds what the
                     namespace needed from above; 0 when no GC ran meanwhile);
   live-after-mb     heap live after a full GC once it finished: what it leaves behind for the
                     rest of the group. It should stay flat along a group. Measured once 2 s of
                     tests have run since the last measurement, else `-` (a full GC costs
                     0.2-0.5 s, and most namespaces take less than 2 s);
   live-decls        kernel declarations (ConstantInfo) still live — a bundled Init Env has
                     ~7,300, so this counts the whole environments something still holds.
                     Counted (a class histogram) only when live-after-mb grew by 32 MB or more
                     since the last count, else `-`: the heap walk costs as much as the GC;
   full-gcs          full collections the heap forced while it ran (not the measurement's own):
                     nonzero means the namespace ran close to the heap limit.

   Usage: clojure -M:ci:test-group NS...   (bin/run-unittests)
   Vars with :wip metadata are excluded, as `cognitect.test-runner -e :wip` does."
  (:require [clojure.string :as str]
            [clojure.test :as t])
  (:import [com.sun.management GarbageCollectionNotificationInfo]
           [java.lang.management ManagementFactory MemoryType]
           [javax.management NotificationEmitter NotificationListener ObjectName]
           [javax.management.openmbean CompositeData]))

(def ^:private mb (* 1024.0 1024.0))

(def ^:private peak-after-gc (atom 0))
(def ^:private full-gcs (atom 0))

(defn- install-gc-listener! []
  (let [heap? (set (keep #(when (= MemoryType/HEAP (.getType %)) (.getName %))
                         (ManagementFactory/getMemoryPoolMXBeans)))
        listener (reify NotificationListener
                   (handleNotification [_ n _]
                     (when (= (.getType n) GarbageCollectionNotificationInfo/GARBAGE_COLLECTION_NOTIFICATION)
                       (let [info (GarbageCollectionNotificationInfo/from ^CompositeData (.getUserData n))
                             after (reduce + (for [[pool usage] (.getMemoryUsageAfterGc (.getGcInfo info))
                                                   :when (heap? pool)]
                                               (.getUsed usage)))]
                         (swap! peak-after-gc max after)
                         (when (and (= "end of major GC" (.getGcAction info))
                                    (not (#{"System.gc()" "Heap Inspection Initiated GC"} (.getGcCause info))))
                           (swap! full-gcs inc))))))]
    (doseq [gc (ManagementFactory/getGarbageCollectorMXBeans)]
      (.addNotificationListener ^NotificationEmitter gc listener nil nil))))

(defn- live-bytes
  "Heap live after a full GC (System/gc is a full collection with G1's default settings)."
  []
  (System/gc)
  (reduce + (keep #(when (= MemoryType/HEAP (.getType %)) (.getUsed (.getUsage %)))
                  (ManagementFactory/getMemoryPoolMXBeans))))

(defn- live-heap
  "{:bytes :decls} live after a full GC: the class histogram collects first, then counts."
  []
  (let [histogram (.invoke (ManagementFactory/getPlatformMBeanServer)
                           (ObjectName. "com.sun.management:type=DiagnosticCommand")
                           "gcClassHistogram" (object-array [(into-array String [])])
                           (into-array String ["[Ljava.lang.String;"]))
        lines (str/split-lines histogram)
        field (fn [re] (some #(some-> (re-find re %) second parse-long) lines))]
    {:bytes (or (field #"^Total\s+\d+\s+(\d+)\s*$") 0)
     :decls (or (field #"^\s*\d+:\s+(\d+)\s+\d+\s+ansatz\.kernel\.ConstantInfo\s*$") 0)}))

(defn- exclude-wip!
  "Hide :wip tests the way cognitect.test-runner's -e :wip does; returns a restore thunk."
  [ns]
  (let [hidden (vec (for [[_ v] (ns-publics ns)
                          :when (and (:test (meta v)) (:wip (meta v)))]
                      v))]
    (doseq [v hidden] (alter-meta! v #(-> % (assoc ::test (:test %)) (dissoc :test))))
    (fn [] (doseq [v hidden] (alter-meta! v #(-> % (assoc :test (::test %)) (dissoc ::test)))))))

(def ^:private measuring-ms (atom 0))
(def ^:private unmeasured-ms
  "Test time since live-after-mb was last measured."
  (atom 0))
(def ^:private counted-at
  "live-after bytes when live-decls was last counted (lowered when the heap shrinks)."
  (atom 0))

(defn- run-namespace [ns]
  (reset! peak-after-gc 0)
  (reset! full-gcs 0)
  (let [start (System/nanoTime)
        counters (try
                   (require ns)
                   (let [restore (exclude-wip! ns)]
                     (try
                       (if (some (comp :test meta) (vals (ns-publics ns)))
                         (t/test-ns ns)
                         {:test 0 :pass 0 :fail 0 :error 0})
                       (finally (restore))))
                   (catch Throwable e
                     (println "ERROR loading or running" ns)
                     (.printStackTrace e)
                     {:test 0 :pass 0 :fail 0 :error 1}))
        end (System/nanoTime)
        ms (quot (- end start) 1000000)
        forced @full-gcs
        bytes (when (>= (swap! unmeasured-ms + ms) 2000)
                (reset! unmeasured-ms 0)
                (live-bytes))
        decls (when (and bytes (>= bytes (+ @counted-at (* 32 mb))))
                (let [{:keys [bytes decls]} (live-heap)] (reset! counted-at bytes) decls))]
    (when (and bytes (< bytes @counted-at)) (reset! counted-at bytes))
    (swap! measuring-ms + (quot (- (System/nanoTime) end) 1000000))
    (println (format "NS-STATS %s ms=%d peak-after-gc-mb=%.0f live-after-mb=%s live-decls=%s full-gcs=%d"
                     ns ms (/ (max @peak-after-gc (or bytes 0)) mb)
                     (if bytes (format "%.0f" (/ bytes mb)) "-") (or decls "-") forced))
    (flush)
    counters))

(defn -main [& names]
  (install-gc-listener!)
  ;; Load the code every namespace shares first, so the first namespace's time is its own.
  (let [start (System/nanoTime)]
    (require 'ansatz.core 'ansatz.fixtures 'ansatz.test-env)
    (println (format "RUNNER-STARTUP ms=%d live-after-mb=%.0f"
                     (quot (- (System/nanoTime) start) 1000000) (/ (reset! counted-at (live-bytes)) mb))))
  (let [totals (apply merge-with + {:test 0 :pass 0 :fail 0 :error 0}
                      (mapv run-namespace (map symbol names)))
        {:keys [test pass fail error]} totals]
    (println (format "RUNNER-MEASUREMENT ms=%d (full GCs for live-after-mb) live-decls=%d"
                     @measuring-ms (:decls (live-heap))))
    (println (format "\nRan %d tests containing %d assertions.\n%d failures, %d errors."
                     test (+ pass fail error) fail error))
    (shutdown-agents)
    (System/exit (if (zero? (+ fail error)) 0 1))))

(apply -main *command-line-args*)

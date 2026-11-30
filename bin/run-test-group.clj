(ns ci.run-test-group
  "Run test namespaces in one JVM, one namespace at a time, and report each namespace's
   wall time and heap: the peak heap in use after any GC while it ran (what an OOM is about)
   and the heap still live after a full GC once it finished (what it leaves to the next one).

   Usage: clojure -M:ci:test-group bin/run-test-group.clj NS...
   Vars with :wip metadata are excluded, as `cognitect.test-runner -e :wip` does."
  (:require [clojure.string :as str]
            [clojure.test :as t])
  (:import [com.sun.management GarbageCollectionNotificationInfo]
           [java.lang.management ManagementFactory MemoryType]
           [javax.management NotificationEmitter NotificationListener]
           [javax.management.openmbean CompositeData]))

(def ^:private mb (* 1024.0 1024.0))

(defn- heap-pools []
  (filter #(= MemoryType/HEAP (.getType %)) (ManagementFactory/getMemoryPoolMXBeans)))

(defn- heap-used []
  (reduce + (map #(.getUsed (.getUsage %)) (heap-pools))))

(def ^:private peak-after-gc
  "Largest heap occupancy observed right after a GC since the last reset."
  (atom 0))

(defn- install-gc-listener! []
  (let [heap-names (set (map #(.getName %) (heap-pools)))
        listener (reify NotificationListener
                   (handleNotification [_ n _]
                     (when (= (.getType n) GarbageCollectionNotificationInfo/GARBAGE_COLLECTION_NOTIFICATION)
                       (let [info (GarbageCollectionNotificationInfo/from ^CompositeData (.getUserData n))
                             after (reduce + (for [[pool usage] (.getMemoryUsageAfterGc (.getGcInfo info))
                                                   :when (heap-names pool)]
                                               (.getUsed usage)))]
                         (swap! peak-after-gc max after)))))]
    (doseq [gc (ManagementFactory/getGarbageCollectorMXBeans)]
      (.addNotificationListener ^NotificationEmitter gc listener nil nil))))

(defn- live-heap
  "Heap in use after a full GC (System/gc is a full collection with G1's default settings)."
  []
  (System/gc)
  (heap-used))

(defn- exclude-wip!
  "Hide :wip tests the way cognitect.test-runner's -e :wip does; returns a restore thunk."
  [ns]
  (let [hidden (vec (for [[_ v] (ns-publics ns)
                          :when (and (:test (meta v)) (:wip (meta v)))]
                      v))]
    (doseq [v hidden] (alter-meta! v #(-> % (assoc ::test (:test %)) (dissoc :test))))
    (fn [] (doseq [v hidden] (alter-meta! v #(-> % (assoc :test (::test %)) (dissoc ::test)))))))

(defn- run-namespace [ns]
  (reset! peak-after-gc 0)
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
        ms (quot (- (System/nanoTime) start) 1000000)
        live (live-heap)]
    (println (format "NS-STATS %s ms=%d peak-after-gc-mb=%.0f live-after-mb=%.0f"
                     ns ms (/ (max @peak-after-gc live) mb) (/ live mb)))
    (flush)
    counters))

(defn -main [& names]
  (install-gc-listener!)
  (let [nses (map symbol names)
        totals (apply merge-with + {:test 0 :pass 0 :fail 0 :error 0}
                      (mapv run-namespace nses))
        {:keys [test pass fail error]} totals]
    (println (format "\nRan %d tests containing %d assertions.\n%d failures, %d errors."
                     test (+ pass fail error) fail error))
    (shutdown-agents)
    (System/exit (if (zero? (+ fail error)) 0 1))))

(apply -main *command-line-args*)

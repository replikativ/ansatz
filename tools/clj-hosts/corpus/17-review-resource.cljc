;; Review probes that hit host resource limits (modules/clj-core/doc/clj-core-design.md §10): run on the hosts
;; only (`bb hosts --corpus corpus/17-review-resource.cljc`). The model has no stack limit, so
;; it would compute the deep recursion (given the moves) where every host throws.

{:section "review: resource limits" :predict :S}
{:id :rev/catch-stack-overflow
 :setup [(defn probe-rev-deep [n] (if (zero? n) 0 (inc (probe-rev-deep (dec n)))))]
 :form (try (probe-rev-deep 1000000) (catch #?(:clj Throwable :cljs :default) _ :overflow))}

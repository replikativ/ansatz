<!-- Host claims of corpus/16-review.cljc and 17-review-resource.cljc (bb hosts --runs 1, 2026-11-29). -->
# Review probes on the five hosts

| probe | clj-1.12 | clj-1.13 | bb | cljs | nbb |
|---|---|---|---|---|---|
| `:rev/hint-double-param` | `{:v [:double "1.0"]}` | `{:v [:double "1.0"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:rev/hint-long-param-double` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:double "1.5"]}` | `{:v :not-compiled}` | `{:v :not-compiled}` |
| `:rev/hint-long-param-char` | `{:throws :error}` | `{:throws :error}` | `{:v [:char "a"]}` | `{:v :not-compiled}` | `{:v :not-compiled}` |
| `:rev/hint-long-param-string` | `{:throws :error}` | `{:throws :error}` | `{:v "a"}` | `{:v "a"}` | `{:v "a"}` |
| `:rev/hint-return-long` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:double "1.5"]}` | `{:v :not-compiled}` | `{:v :not-compiled}` |
| `:rev/hint-defn-double` | `{:v [:double "2.0"]}` | `{:v [:double "2.0"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` |
| `:rev/hint-object-tag` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:rev/const-redef` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:rejected true}` | `{:v [:int "1"]}` |
| `:rev/vector-meta-throws` | `{:throws :ex-info, :msg "meta", :data [:map []]}` | `{:throws :ex-info, :msg "meta", :data [:map []]}` | `{:throws :ex-info, :msg "meta", :data [:map []]}` | `{:throws :ex-info, :msg "meta", :data [:map []]}` | `{:throws :ex-info, :msg "meta", :data [:map []]}` |
| `:rev/fn-meta-throws` | `{:throws :ex-info, :msg "meta", :data [:map []]}` | `{:throws :ex-info, :msg "meta", :data [:map []]}` | `{:throws :ex-info, :msg "meta", :data [:map []]}` | `{:throws :ex-info, :msg "meta", :data [:map []]}` | `{:throws :ex-info, :msg "meta", :data [:map []]}` |
| `:rev/def-meta-throws` | `{:throws :ex-info, :msg "meta", :data [:map []]}` | `{:throws :ex-info, :msg "meta", :data [:map []]}` | `{:throws :ex-info, :msg "meta", :data [:map []]}` | `{:v [:int "1"]}` | `{:throws :ex-info, :msg "meta", :data [:map []]}` |
| `:rev/throw-nil-cce` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:v :caught}` | `{:v :caught}` |
| `:rev/throw-nil-exception` | `{:v :caught}` | `{:v :caught}` | `{:v :caught}` | `{:v :caught}` | `{:v :caught}` |
| `:rev/get-vec-2p32` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v nil}` | `{:v nil}` |
| `:rev/invoke-vec-2p32` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:throws :error}` | `{:throws :error}` |
| `:rev/assoc-vec-2p32` | `{:v [:vec [:x [:int "2"]]]}` | `{:v [:vec [:x [:int "2"]]]}` | `{:v [:vec [:x [:int "2"]]]}` | `{:throws :error}` | `{:throws :error}` |
| `:rev/nth3-vec-2p32` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:v :d}` | `{:v :d}` |
| `:rev/get-vec-neg` | `{:v :b}` | `{:v :b}` | `{:v :b}` | `{:v nil}` | `{:v nil}` |
| `:rev/get3-vec-2p32` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v :d}` | `{:v :d}` |
| `:rev/apply-rest-list` | `{:v [:list [[:int "1"] [:int "2"]]]}` | `{:v [:list [[:int "1"] [:int "2"]]]}` | `{:v [:list [[:int "1"] [:int "2"]]]}` | `{:v [:list [[:int "1"] [:int "2"]]]}` | `{:v [:list [[:int "1"] [:int "2"]]]}` |
| `:rev/apply-rest-list?` | `{:v true}` | `{:v true}` | `{:v true}` | `{:v true}` | `{:v true}` |
| `:rev/apply-rest-tail-list?` | `{:v true}` | `{:v true}` | `{:v true}` | `{:v true}` | `{:v true}` |
| `:rev/apply-rest-vector-list?` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` |
| `:rev/call-rest-list?` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` |
| `:rev/keys-of-pairs` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` |
| `:rev/vals-of-pairs` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` |
| `:rev/keys-of-entries` | `{:v [:vec [:a]]}` | `{:v [:vec [:a]]}` | `{:v [:vec [:a]]}` | `{:v [:vec [:a]]}` | `{:v [:vec [:a]]}` |
| `:rev/key-of-vector` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` |
| `:rev/map-entry?-of-first` | `{:v [:vec [true false]]}` | `{:v [:vec [true false]]}` | `{:v [:vec [true false]]}` | `{:v [:vec [true false]]}` | `{:v [:vec [true false]]}` |
| `:rev/redef-clears-dynamic` | `{:throws :error}` | `{:throws :error}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:throws :error}` |
| `:rev/binding-duplicate-var` | `{:v [:vec [[:int "2"] [:int "0"]]]}` | `{:v [:vec [[:int "2"] [:int "0"]]]}` | `{:v [:vec [[:int "2"] [:int "0"]]]}` | `{:v [:vec [[:int "2"] [:int "0"]]]}` | `{:v [:vec [[:int "2"] [:int "0"]]]}` |
| `:rev/binding-parallel` | `{:v [:vec [[:int "10"] [:int "1"]]]}` | `{:v [:vec [[:int "10"] [:int "1"]]]}` | `{:v [:vec [[:int "10"] [:int "1"]]]}` | `{:v [:vec [[:int "10"] [:int "1"]]]}` | `{:v [:vec [[:int "10"] [:int "1"]]]}` |
| `:rev/lazy-sees-redefinition` | `{:v [:vec [[:int "10"] [:int "20"]]]}` | `{:v [:vec [[:int "10"] [:int "20"]]]}` | `{:v [:vec [[:int "10"] [:int "20"]]]}` | `{:throws :error}` | `{:v [:vec [[:int "10"] [:int "20"]]]}` |
| `:rev/catch-stack-overflow` | `{:v :overflow}` | `{:v :overflow}` | `{:v :overflow}` | `{:v :overflow}` | `{:v :overflow}` |

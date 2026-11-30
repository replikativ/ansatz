<!-- Host claims of corpus/22-laziness.cljc (bb hosts --runs 1, 2026-11-30). The S4b design is
     modules/clj-core/doc/clj-core-design.md §10. -->
# Laziness probes on the five hosts

143 probes; 127 make the same claim on all five hosts. Every difference is between the JVM hosts
(clj-1.12, clj-1.13, bb) and the js hosts (cljs, nbb), except where bb's SCI node is re-run
(`:lzx/reforce-*`, `:lzre/bounded-self-force`) and cljs's missing `alter-var-root`.

## S4b: how much an operation forces

| probe | clj-1.12 | clj-1.13 | bb | cljs | nbb |
|---|---|---|---|---|---|
| `:lzf/create-forces-nothing` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` |
| `:lzf/seq-forces-one` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:lzf/first-forces-one` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:lzf/rest-forces-one` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:lzf/next-forces-two` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` |
| `:lzf/empty?-forces-one` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:lzf/second-forces-two` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` |
| `:lzf/nth-1` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` |
| `:lzf/nth-out-of-range` | `{:v [:vec [:nf [:int "2"]]]}` | `{:v [:vec [:nf [:int "2"]]]}` | `{:v [:vec [:nf [:int "2"]]]}` | `{:v [:vec [:nf [:int "2"]]]}` | `{:v [:vec [:nf [:int "2"]]]}` |
| `:lzf/count-forces-all` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` |
| `:lzf/doall` | `{:v [:vec [[:seq [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:seq [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:seq [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:seq [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:seq [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` |
| `:lzf/dorun` | `{:v [:vec [nil [:int "3"]]]}` | `{:v [:vec [nil [:int "3"]]]}` | `{:v [:vec [nil [:int "3"]]]}` | `{:v [:vec [nil [:int "3"]]]}` | `{:v [:vec [nil [:int "3"]]]}` |
| `:lzf/doall-n` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` |
| `:lzf/dorun-n` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` |
| `:lzf/destructure-2` | `{:v [:vec [[:int "1"] [:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"] [:int "2"]]]}` |
| `:lzf/destructure-rest` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` |
| `:lzf/last` | `{:v [:vec [[:int "3"] [:int "3"]]]}` | `{:v [:vec [[:int "3"] [:int "3"]]]}` | `{:v [:vec [[:int "3"] [:int "3"]]]}` | `{:v [:vec [[:int "3"] [:int "3"]]]}` | `{:v [:vec [[:int "3"] [:int "3"]]]}` |
| `:lzf/cons-onto-lazy` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` |
| `:lzf/conj-onto-lazy` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` |
| `:lzf/seq?-forces-nothing` | `{:v [:vec [true true true false false [:int "0"]]]}` | `{:v [:vec [true true true false false [:int "0"]]]}` | `{:v [:vec [true true true false false [:int "0"]]]}` | `{:v [:vec [true true true false false [:int "0"]]]}` | `{:v [:vec [true true true false false [:int "0"]]]}` |
| `:lzf/reduce-early` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` |
| `:lzf/into-vector` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` |
| `:lzf/take-2` | `{:v [:vec [[:vec [[:int "1"] [:int "2"]]] [:int "2"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"]]] [:int "2"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"]]] [:int "2"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"]]] [:int "2"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"]]] [:int "2"]]]}` |
| `:lzf/drop-2-unforced` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` |
| `:lzf/drop-2-seq` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` |
| `:lzf/take-while` | `{:v [:vec [[:vec [[:int "1"]]] [:int "2"]]]}` | `{:v [:vec [[:vec [[:int "1"]]] [:int "2"]]]}` | `{:v [:vec [[:vec [[:int "1"]]] [:int "2"]]]}` | `{:v [:vec [[:vec [[:int "1"]]] [:int "2"]]]}` | `{:v [:vec [[:vec [[:int "1"]]] [:int "2"]]]}` |
| `:lzf/concat-unforced` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` |
| `:lzf/concat-first` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:lzf/lazy-seq-body-unforced` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` |
| `:lzf/lazy-seq-realized-once` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |

## S4b: demand of =, hash, str and apply

| probe | clj-1.12 | clj-1.13 | bb | cljs | nbb |
|---|---|---|---|---|---|
| `:lzd/eq-lazy-left` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` |
| `:lzd/eq-vector-left` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` |
| `:lzd/eq-list-left` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` | `{:v [:vec [false [:int "1"]]]}` |
| `:lzd/eq-lazy-lazy` | `{:v [:vec [false [:int "4"]]]}` | `{:v [:vec [false [:int "4"]]]}` | `{:v [:vec [false [:int "4"]]]}` | `{:v [:vec [false [:int "4"]]]}` | `{:v [:vec [false [:int "4"]]]}` |
| `:lzd/eq-prefix-equal` | `{:v [:vec [false [:int "3"]]]}` | `{:v [:vec [false [:int "3"]]]}` | `{:v [:vec [false [:int "3"]]]}` | `{:v [:vec [false [:int "3"]]]}` | `{:v [:vec [false [:int "3"]]]}` |
| `:lzd/eq-shorter-lazy` | `{:v [:vec [false [:int "3"]]]}` | `{:v [:vec [false [:int "3"]]]}` | `{:v [:vec [false [:int "3"]]]}` | `{:v [:vec [false [:int "3"]]]}` | `{:v [:vec [false [:int "3"]]]}` |
| `:lzd/eq-infinite-left` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` |
| `:lzd/eq-infinite-iterate-left` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` |
| `:lzd/hash-forces-all` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` |
| `:lzd/str-forces-all` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` |
| `:lzd/pr-str-forces-all` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` |
| `:lzd/apply-variadic` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` |
| `:lzd/apply-fixed` | `{:v [:vec [[:int "1"] [:int "4"]]]}` | `{:v [:vec [[:int "1"] [:int "4"]]]}` | `{:v [:vec [[:int "1"] [:int "4"]]]}` | `{:v [:vec [[:int "1"] [:int "4"]]]}` | `{:v [:vec [[:int "1"] [:int "4"]]]}` |
| `:lzd/apply-mixed` | `{:v [:vec [[:int "1"] [:int "3"]]]}` | `{:v [:vec [[:int "1"] [:int "3"]]]}` | `{:v [:vec [[:int "1"] [:int "3"]]]}` | `{:v [:vec [[:int "1"] [:int "3"]]]}` | `{:v [:vec [[:int "1"] [:int "3"]]]}` |
| `:lzd/vec-of-map` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` |

## S4b: realized? and the memo states

| probe | clj-1.12 | clj-1.13 | bb | cljs | nbb |
|---|---|---|---|---|---|
| `:lzr/fresh` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` |
| `:lzr/after-seq` | `{:v true}` | `{:v true}` | `{:v true}` | `{:v true}` | `{:v true}` |
| `:lzr/rest-of-map-cell` | `{:v [:vec [true false]]}` | `{:v [:vec [true false]]}` | `{:v [:vec [true false]]}` | `{:v [:vec [true false]]}` | `{:v [:vec [true false]]}` |
| `:lzr/inner-unwrapped` | `{:v [:vec [true false]]}` | `{:v [:vec [true false]]}` | `{:v [:vec [true false]]}` | `{:v [:vec [true true]]}` | `{:v [:vec [true true]]}` |
| `:lzr/inside-own-thunk` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` |
| `:lzr/after-throw` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` |
| `:lzr/iterate-head` | `{:v true}` | `{:v true}` | `{:v true}` | `{:v true}` | `{:v true}` |
| `:lzr/iterate-rest` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` |
| `:lzr/cycle` | `{:v true}` | `{:v true}` | `{:v true}` | `{:v true}` | `{:v true}` |
| `:lzr/cycle-rest` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v false}` |
| `:lzr/repeat` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:v false}` | `{:v false}` |
| `:lzr/range` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` |
| `:lzr/cons-cell` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` | `{:throws :error}` |
| `:lzr/empty-lazy` | `{:v [:vec [false nil true]]}` | `{:v [:vec [false nil true]]}` | `{:v [:vec [false nil true]]}` | `{:v [:vec [false nil true]]}` | `{:v [:vec [false nil true]]}` |

## S4b: exceptions at realization and re-forcing

| probe | clj-1.12 | clj-1.13 | bb | cljs | nbb |
|---|---|---|---|---|---|
| `:lzx/caught-at-force` | `{:v [:vec [:caught [:map [[:x [:int "1"]]]]]]}` | `{:v [:vec [:caught [:map [[:x [:int "1"]]]]]]}` | `{:v [:vec [:caught [:map [[:x [:int "1"]]]]]]}` | `{:v [:vec [:caught [:map [[:x [:int "1"]]]]]]}` | `{:v [:vec [:caught [:map [[:x [:int "1"]]]]]]}` |
| `:lzx/not-caught-at-creation` | `{:v :later}` | `{:v :later}` | `{:v :later}` | `{:v :later}` | `{:v :later}` |
| `:lzx/throw-mid-chunk` | `{:v [:vec [:t [:int "4"]]]}` | `{:v [:vec [:t [:int "4"]]]}` | `{:v [:vec [:t [:int "4"]]]}` | `{:v [:vec [[:int "0"] [:int "1"]]]}` | `{:v [:vec [[:int "0"] [:int "1"]]]}` |
| `:lzx/throw-second-cell` | `{:v [:vec [[:int "1"] :t [:int "2"]]]}` | `{:v [:vec [[:int "1"] :t [:int "2"]]]}` | `{:v [:vec [[:int "1"] :t [:int "2"]]]}` | `{:v [:vec [[:int "1"] :t [:int "2"]]]}` | `{:v [:vec [[:int "1"] :t [:int "2"]]]}` |
| `:lzx/reforce-closing-over-local` | `{:v [:vec [:first :second [:int "1"]]]}` | `{:v [:vec [:first :second [:int "1"]]]}` | `{:v [:vec [:first nil [:int "1"]]]}` | `{:v [:vec [:first [:seq [:ok]] [:int "2"]]]}` | `{:v [:vec [:first [:seq [:ok]] [:int "2"]]]}` |
| `:lzx/reforce-closed-thunk` | `{:v [:vec [:first [:vec [:ok]] [:int "2"]]]}` | `{:v [:vec [:first [:vec [:ok]] [:int "2"]]]}` | `{:v [:vec [:first [:vec []] [:int "1"]]]}` | `{:v [:vec [:first [:vec [:ok]] [:int "2"]]]}` | `{:v [:vec [:first [:vec [:ok]] [:int "2"]]]}` |
| `:lzx/reforce-map-cell` | `{:v [:vec [:first nil [:int "1"]]]}` | `{:v [:vec [:first nil [:int "1"]]]}` | `{:v [:vec [:first nil [:int "1"]]]}` | `{:v [:vec [:first [:int "7"] [:int "2"]]]}` | `{:v [:vec [:first [:int "7"] [:int "2"]]]}` |
| `:lzx/non-seqable-result` | `{:v [:vec [:first nil true]]}` | `{:v [:vec [:first nil true]]}` | `{:v [:vec [:first nil true]]}` | `{:v [:vec [:first :second true]]}` | `{:v [:vec [:first :second true]]}` |
| `:lzx/throw-at-observation` | `{:throws :ex-info, :msg "obs", :data [:map [[:x [:int "2"]]]]}` | `{:throws :ex-info, :msg "obs", :data [:map [[:x [:int "2"]]]]}` | `{:throws :ex-info, :msg "obs", :data [:map [[:x [:int "2"]]]]}` | `{:throws :ex-info, :msg "obs", :data [:map [[:x [:int "2"]]]]}` | `{:throws :ex-info, :msg "obs", :data [:map [[:x [:int "2"]]]]}` |
| `:lzx/finally-runs-before-force` | `{:v [:vec [:finally [:vec [:elem [:int "1"]]]]]}` | `{:v [:vec [:finally [:vec [:elem [:int "1"]]]]]}` | `{:v [:vec [:finally [:vec [:elem [:int "1"]]]]]}` | `{:v [:vec [:finally [:vec [:elem [:int "1"]]]]]}` | `{:v [:vec [:finally [:vec [:elem [:int "1"]]]]]}` |

## S4b: dynamic bindings and vars at realization

| probe | clj-1.12 | clj-1.13 | bb | cljs | nbb |
|---|---|---|---|---|---|
| `:lzb/forced-inside-binding` | `{:v [:vec [[:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "2"] [:int "2"]]]}` |
| `:lzb/created-outside-forced-inside` | `{:v [:vec [[:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "2"] [:int "2"]]]}` | `{:v [:vec [[:int "2"] [:int "2"]]]}` |
| `:lzb/created-inside-forced-outside` | `{:v [:vec [[:int "1"] [:int "1"]]]}` | `{:v [:vec [[:int "1"] [:int "1"]]]}` | `{:v [:vec [[:int "1"] [:int "1"]]]}` | `{:v [:vec [[:int "1"] [:int "1"]]]}` | `{:v [:vec [[:int "1"] [:int "1"]]]}` |
| `:lzb/partial-unchunked` | `{:v [:vec [[:int "2"] [:vec [[:int "2"] [:int "1"]]]]]}` | `{:v [:vec [[:int "2"] [:vec [[:int "2"] [:int "1"]]]]]}` | `{:v [:vec [[:int "2"] [:vec [[:int "2"] [:int "1"]]]]]}` | `{:v [:vec [[:int "2"] [:vec [[:int "2"] [:int "1"]]]]]}` | `{:v [:vec [[:int "2"] [:vec [[:int "2"] [:int "1"]]]]]}` |
| `:lzb/partial-chunked` | `{:v [:vec [[:int "2"] [:vec [[:int "2"] [:int "2"]]]]]}` | `{:v [:vec [[:int "2"] [:vec [[:int "2"] [:int "2"]]]]]}` | `{:v [:vec [[:int "2"] [:vec [[:int "2"] [:int "2"]]]]]}` | `{:v [:vec [[:int "2"] [:vec [[:int "2"] [:int "1"]]]]]}` | `{:v [:vec [[:int "2"] [:vec [[:int "2"] [:int "1"]]]]]}` |
| `:lzb/set!-in-thunk` | `{:v [:int "5"]}` | `{:v [:int "5"]}` | `{:v [:int "5"]}` | `{:v [:int "5"]}` | `{:v [:int "5"]}` |
| `:lzb/var-redef-between` | `{:v [:vec [[:int "10"] [:int "200"]]]}` | `{:v [:vec [[:int "10"] [:int "200"]]]}` | `{:v [:vec [[:int "10"] [:int "200"]]]}` | `{:throws :error}` | `{:v [:vec [[:int "10"] [:int "200"]]]}` |
| `:lzb/atom-read-at-force` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` | `{:v [:vec [[:int "1"] [:int "2"]]]}` |

## S4b: chunking by source

| probe | clj-1.12 | clj-1.13 | bb | cljs | nbb |
|---|---|---|---|---|---|
| `:chs/vector-33` | `{:v [:int "40"]}` | `{:v [:int "40"]}` | `{:v [:int "40"]}` | `{:v [:int "40"]}` | `{:v [:int "40"]}` |
| `:chs/vector-tail` | `{:v [:int "40"]}` | `{:v [:int "40"]}` | `{:v [:int "40"]}` | `{:v [:int "40"]}` | `{:v [:int "40"]}` |
| `:chs/rest-vector` | `{:v [:int "31"]}` | `{:v [:int "31"]}` | `{:v [:int "31"]}` | `{:v [:int "31"]}` | `{:v [:int "31"]}` |
| `:chs/next-vector` | `{:v [:int "31"]}` | `{:v [:int "31"]}` | `{:v [:int "31"]}` | `{:v [:int "31"]}` | `{:v [:int "31"]}` |
| `:chs/drop-vector` | `{:v [:int "27"]}` | `{:v [:int "27"]}` | `{:v [:int "27"]}` | `{:v [:int "27"]}` | `{:v [:int "27"]}` |
| `:chs/nthnext-vector` | `{:v [:int "27"]}` | `{:v [:int "27"]}` | `{:v [:int "27"]}` | `{:v [:int "27"]}` | `{:v [:int "27"]}` |
| `:chs/subvec` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:chs/rest-range` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:chs/drop-range` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:chs/range-start-step` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:chs/range-double` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:chs/rest-range-double` | `{:v [:int "31"]}` | `{:v [:int "31"]}` | `{:v [:int "31"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:chs/string` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:chs/array-map` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:chs/hash-map` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:chs/repeat-n` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:chs/repeat-inf` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:chs/cycle` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:chs/keys` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:chs/rest-args` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:chs/seq-of-vector-chunked?` | `{:v [:vec [true true false true false]]}` | `{:v [:vec [true true false true false]]}` | `{:v [:vec [true true false true false]]}` | `{:v [:vec [false false false true false]]}` | `{:v [:vec [false false false true false]]}` |
| `:chs/chunked?-infinite-range` | `{:v false}` | `{:v false}` | `{:v false}` | `{:v true}` | `{:v true}` |
| `:chs/chunked?-of-map` | `{:v [:vec [true false false]]}` | `{:v [:vec [true false false]]}` | `{:v [:vec [true false false]]}` | `{:v [:vec [false false false]]}` | `{:v [:vec [false false false]]}` |

## S4b: chunking through transformations

| probe | clj-1.12 | clj-1.13 | bb | cljs | nbb |
|---|---|---|---|---|---|
| `:cht/map-map` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` |
| `:cht/filter-sparse` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` |
| `:cht/filter-none` | `{:v [:vec [nil [:int "100"]]]}` | `{:v [:vec [nil [:int "100"]]]}` | `{:v [:vec [nil [:int "100"]]]}` | `{:v [:vec [nil [:int "100"]]]}` | `{:v [:vec [nil [:int "100"]]]}` |
| `:cht/remove` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:cht/keep-indexed` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:cht/map-indexed` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:cht/concat-chunked` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:cht/lazy-cat` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:cht/take-then-map` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:cht/drop-then-map` | `{:v [:int "63"]}` | `{:v [:int "63"]}` | `{:v [:int "63"]}` | `{:v [:int "63"]}` | `{:v [:int "63"]}` |
| `:cht/take-while-map` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:cht/partition` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:cht/interleave` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:cht/distinct` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:cht/for-when` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:cht/for-nested` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` | `{:v [:int "32"]}` |
| `:cht/nth-32` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` |
| `:cht/second-chunk-via-rest` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` | `{:v [:int "64"]}` |
| `:cht/reduce-early-chunked` | `{:v [:vec [[:int "1"] [:int "32"]]]}` | `{:v [:vec [[:int "1"] [:int "32"]]]}` | `{:v [:vec [[:int "1"] [:int "32"]]]}` | `{:v [:vec [[:int "1"] [:int "32"]]]}` | `{:v [:vec [[:int "1"] [:int "32"]]]}` |
| `:cht/some-chunked` | `{:v [:vec [[:int "40"] [:int "64"]]]}` | `{:v [:vec [[:int "40"] [:int "64"]]]}` | `{:v [:vec [[:int "40"] [:int "64"]]]}` | `{:v [:vec [[:int "40"] [:int "64"]]]}` | `{:v [:vec [[:int "40"] [:int "64"]]]}` |
| `:cht/list?-of-cells` | `{:v [:vec [false false false false]]}` | `{:v [:vec [false false false false]]}` | `{:v [:vec [false false false false]]}` | `{:v [:vec [true true false true]]}` | `{:v [:vec [true true false true]]}` |

## S4b: infinite sources

| probe | clj-1.12 | clj-1.13 | bb | cljs | nbb |
|---|---|---|---|---|---|
| `:inf/take-range` | `{:v [:seq [[:int "0"] [:int "1"] [:int "2"] [:int "3"] [:int "4"]]]}` | `{:v [:seq [[:int "0"] [:int "1"] [:int "2"] [:int "3"] [:int "4"]]]}` | `{:v [:seq [[:int "0"] [:int "1"] [:int "2"] [:int "3"] [:int "4"]]]}` | `{:v [:seq [[:int "0"] [:int "1"] [:int "2"] [:int "3"] [:int "4"]]]}` | `{:v [:seq [[:int "0"] [:int "1"] [:int "2"] [:int "3"] [:int "4"]]]}` |
| `:inf/nth-range` | `{:v [:int "100"]}` | `{:v [:int "100"]}` | `{:v [:int "100"]}` | `{:v [:int "100"]}` | `{:v [:int "100"]}` |
| `:inf/filter-range` | `{:v [:int "1001"]}` | `{:v [:int "1001"]}` | `{:v [:int "1001"]}` | `{:v [:int "1001"]}` | `{:v [:int "1001"]}` |
| `:inf/take-iterate-drop` | `{:v [:seq [[:int "10"] [:int "11"] [:int "12"]]]}` | `{:v [:seq [[:int "10"] [:int "11"] [:int "12"]]]}` | `{:v [:seq [[:int "10"] [:int "11"] [:int "12"]]]}` | `{:v [:seq [[:int "10"] [:int "11"] [:int "12"]]]}` | `{:v [:seq [[:int "10"] [:int "11"] [:int "12"]]]}` |
| `:inf/take-cycle` | `{:v [:seq [[:int "1"] [:int "2"] [:int "3"] [:int "1"] [:int "2"]]]}` | `{:v [:seq [[:int "1"] [:int "2"] [:int "3"] [:int "1"] [:int "2"]]]}` | `{:v [:seq [[:int "1"] [:int "2"] [:int "3"] [:int "1"] [:int "2"]]]}` | `{:v [:seq [[:int "1"] [:int "2"] [:int "3"] [:int "1"] [:int "2"]]]}` | `{:v [:seq [[:int "1"] [:int "2"] [:int "3"] [:int "1"] [:int "2"]]]}` |
| `:inf/take-repeat` | `{:v [:seq [:x :x]]}` | `{:v [:seq [:x :x]]}` | `{:v [:seq [:x :x]]}` | `{:v [:seq [:x :x]]}` | `{:v [:seq [:x :x]]}` |
| `:inf/lazy-cat-range` | `{:v [:seq [:a [:int "0"] [:int "1"] [:int "2"]]]}` | `{:v [:seq [:a [:int "0"] [:int "1"] [:int "2"]]]}` | `{:v [:seq [:a [:int "0"] [:int "1"] [:int "2"]]]}` | `{:v [:seq [:a [:int "0"] [:int "1"] [:int "2"]]]}` | `{:v [:seq [:a [:int "0"] [:int "1"] [:int "2"]]]}` |
| `:inf/map-two-infinite` | `{:v [:seq [[:int "10"] [:int "12"] [:int "14"]]]}` | `{:v [:seq [[:int "10"] [:int "12"] [:int "14"]]]}` | `{:v [:seq [[:int "10"] [:int "12"] [:int "14"]]]}` | `{:v [:seq [[:int "10"] [:int "12"] [:int "14"]]]}` | `{:v [:seq [[:int "10"] [:int "12"] [:int "14"]]]}` |
| `:inf/fib` | `{:v [:int "12586269025"]}` | `{:v [:int "12586269025"]}` | `{:v [:int "12586269025"]}` | `{:v [:int "12586269025"]}` | `{:v [:int "12586269025"]}` |
| `:inf/repeatedly` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] [:int "3"]]] [:int "3"]]]}` |
| `:inf/count-take-range` | `{:v [:int "100000"]}` | `{:v [:int "100000"]}` | `{:v [:int "100000"]}` | `{:v [:int "100000"]}` | `{:v [:int "100000"]}` |
| `:inf/iterate-calls-nth` | `{:v [:vec [[:int "5"] [:int "5"]]]}` | `{:v [:vec [[:int "5"] [:int "5"]]]}` | `{:v [:vec [[:int "5"] [:int "5"]]]}` | `{:v [:vec [[:int "5"] [:int "5"]]]}` | `{:v [:vec [[:int "5"] [:int "5"]]]}` |
| `:inf/iterate-calls-first` | `{:v [:vec [[:int "0"] [:int "0"]]]}` | `{:v [:vec [[:int "0"] [:int "0"]]]}` | `{:v [:vec [[:int "0"] [:int "0"]]]}` | `{:v [:vec [[:int "0"] [:int "0"]]]}` | `{:v [:vec [[:int "0"] [:int "0"]]]}` |
| `:inf/iterate-calls-rest` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` |
| `:inf/iterate-calls-next` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` | `{:v [:int "0"]}` |
| `:inf/iterate-calls-rest-rest` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:inf/iterate-memo` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` | `{:v [:int "3"]}` |
| `:inf/cycle-seqs-at-creation` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` | `{:v [:int "1"]}` |
| `:inf/cycle-memo` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` | `{:v [:int "2"]}` |
| `:inf/iterate-throws-later` | `{:v [:vec [[:int "2"] :t]]}` | `{:v [:vec [[:int "2"] :t]]}` | `{:v [:vec [[:int "2"] :t]]}` | `{:v [:vec [[:int "2"] :t]]}` | `{:v [:vec [[:int "2"] :t]]}` |
| `:inf/range-zero-step` | `{:v [:seq [[:int "1"] [:int "1"] [:int "1"]]]}` | `{:v [:seq [[:int "1"] [:int "1"] [:int "1"]]]}` | `{:v [:seq [[:int "1"] [:int "1"] [:int "1"]]]}` | `{:v [:seq [[:int "1"] [:int "1"] [:int "1"]]]}` | `{:v [:seq [[:int "1"] [:int "1"] [:int "1"]]]}` |

## S4b: re-entrant forcing (bounded)

| probe | clj-1.12 | clj-1.13 | bb | cljs | nbb |
|---|---|---|---|---|---|
| `:lzre/bounded-self-force` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] :base]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] :base]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"]]] [:int "1"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] :base]] [:int "3"]]]}` | `{:v [:vec [[:vec [[:int "1"] [:int "2"] :base]] [:int "3"]]]}` |

## S4b: two threads force one lazy seq (JVM hosts)

| probe | clj-1.12 | clj-1.13 | bb | cljs | nbb |
|---|---|---|---|---|---|
| `:lzc/two-futures-force-once` | `{:v [:vec [[:seq [[:int "1"]]] [:seq [[:int "1"]]] [:int "1"]]]}` | `{:v [:vec [[:seq [[:int "1"]]] [:seq [[:int "1"]]] [:int "1"]]]}` | `{:v [:vec [[:seq [[:int "1"]]] [:seq [[:int "1"]]] [:int "1"]]]}` | `{:v :no-threads}` | `{:v :no-threads}` |

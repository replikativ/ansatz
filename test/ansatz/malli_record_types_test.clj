(ns ansatz.malli-record-types-test
  "Malli shapes beyond plain maps of scalars:
   optional keys, namespaced keys, scalars written with properties, JVM date/decimal values,
   local registries, recursive references and primitive-tagged unions."
  (:require [clojure.test :refer [deftest testing is]]
            [malli.core :as m]
            [malli.registry :as mr]
            [malli.experimental.time :as met]
            [ansatz.core :as a]
            [ansatz.malli :as am]
            [ansatz.kernel.env :as env]
            [ansatz.kernel.expr :as e]
            [ansatz.kernel.name :as name])
  (:import [java.time LocalDate OffsetDateTime ZoneOffset]))

(defonce ^:private booted (delay (binding [a/*verbose* false] (a/load-init!))))

(def ^:private time-registry
  "The default schemas plus the java.time schemas and a :decimal (as the malli-decimal
   library registers it), a registry of the kind real schemas are built with."
  (mr/composite-registry (m/default-schemas) (met/schemas)
                         {:decimal (m/-simple-schema {:type :decimal :pred decimal?})}))

(defn- ->s [s] (e/->string (am/schema->type-expr s)))

(defn- head [s]
  (let [[h _] (e/get-app-fn-args (am/schema->type-expr s))]
    (when (e/const? h) (name/->string (e/const-name h)))))

(defn- define! [sym form]
  (binding [a/*verbose* false
            *ns* (find-ns 'ansatz.malli-record-types-test)]
    (when-not (env/lookup (a/env) (name/from-string (str sym)))
      (eval form)))
  @(ns-resolve 'ansatz.malli-record-types-test sym))

(defn- field-types
  "The kernel types of a synthesized record's fields, in declared order."
  [record-schema]
  (let [t (am/schema->type-expr record-schema)
        mk (env/lookup (a/env) (name/from-string (str (e/->string t) ".mk")))]
    (loop [ty (.type mk) acc []]
      (if (e/forall? ty)
        (recur (e/forall-body ty) (conj acc (e/->string (e/forall-type ty))))
        acc))))

(deftest test-optional-keys-are-option-fields
  @booted
  (testing "{:optional true} makes the field Option T; a required field stays T"
    (is (= ["String" "(Option.{0} String)"]
           (field-types [:map [:code :string] [:display {:optional true} :string]]))))
  (testing "an optional and a required entry of the same type are different records"
    (is (not= (->s [:map [:k :string]]) (->s [:map [:k {:optional true} :string]]))))
  (testing "entry properties other than :optional annotate only"
    (is (= ["Int" "(Option.{0} String)"]
           (field-types [:map [:Id {:doc/offset 1} [:int {:doc/kind "id"}]]
                         [:Name {:doc/offset 2 :optional true} [:string {:doc/kind "text"}]]])))))

(m/=> mpt-display [:=> [:cat [:map [:code :string] [:display {:optional true} :string]]] :string])

(m/=> mpt-has-display [:=> [:cat [:map [:code :string] [:display {:optional true} :string]]] :boolean])

(m/=> mpt-coding [:=> [:cat :string]
                  [:map [:code :string] [:display {:optional true} :string]]])

(deftest test-optional-keys-at-runtime
  @booted
  (testing "(:k m default) on an optional key is the default when the key is absent"
    (let [f (define! 'mpt-display '(ansatz.core/defn mpt-display [c] (:display c (:code c))))]
      (is (= "Widget" (f {:code "c-718" :display "Widget"})))
      (is (= "c-718" (f {:code "c-718"})) "absent key reads as none")))
  (testing "if-some over an optional key"
    (let [f (define! 'mpt-has-display
              '(ansatz.core/defn mpt-has-display [c] (if-some [d (:display c)] true false)))]
      (is (true? (f {:code "x" :display "y"})))
      (is (false? (f {:code "x"})))))
  (testing "a built record omits an optional key whose value is none"
    (let [f (define! 'mpt-coding
              '(ansatz.core/defn mpt-coding [code] {:code code :display nil}))]
      (is (= {:code "abc"} (f "abc")))
      (is (m/validate [:map [:code :string] [:display {:optional true} :string]] (f "abc"))
          "the result validates against the declared schema")))
  (testing "the differential lane generates absent keys and agrees with the kernel"
    (is (= 20 (:ok (am/check-verified! 'ansatz.malli-record-types-test 'mpt-display :runs 20))))
    (is (= 20 (:ok (am/check-verified! 'ansatz.malli-record-types-test 'mpt-has-display :runs 20))))))

(m/=> mpt-system [:=> [:cat [:map [:acme.code/code :string]
                              [:acme.code/system {:optional true} :string]
                              [:acme.element/type :string]]]
                  :string])

(deftest test-namespaced-keys
  @booted
  (testing "namespaced keys keep their namespace: two fields named `type` stay distinct"
    (is (= ["String" "String"]
           (field-types [:map [:acme.element/type :string] [:acme.code/type :string]]))))
  (testing "keyword access with a namespaced key reads the right field at runtime"
    (let [f (define! 'mpt-system
              '(ansatz.core/defn mpt-system [c] (:acme.code/system c (:acme.element/type c))))]
      (is (= "http://example.org/codes" (f {:acme.code/code "1" :acme.code/system "http://example.org/codes"
                                    :acme.element/type "Code"})))
      (is (= "Code" (f {:acme.code/code "1" :acme.element/type "Code"}))))))

(deftest test-jvm-value-carriers
  @booted
  (testing "date, time and decimal schemas get their own carrier types"
    (is (= "Decimal" (->s :decimal)))
    (is (= "Decimal" (->s [:decimal {:doc/kind "num"}])) "a scalar with properties")
    (is (= "Number" (->s 'number?)))
    (is (= "LocalDate" (->s [:time/local-date {:doc/kind "date"}])))
    (is (= "LocalDateTime" (->s [:time/local-date-time {:time/format "yyyyMMddHHmm"}])))
    (is (= "OffsetDateTime" (->s :time/offset-date-time)))
    (is (= "LocalTime" (->s :time/local-time)))
    (is (= "Inst" (->s 'inst?)))
    (is (= "URI" (->s 'uri?))))
  (testing "carriers are distinct types, so a date cannot stand where a decimal is expected"
    (is (not= (->s :decimal) (->s :time/local-date))))
  (testing "scalars written with properties translate like the bare tag"
    (is (= "Unit" (->s [:nil {:doc/kind "null"}])))
    (is (= "Opaque" (->s [:any {:doc/kind "any"}])))
    (is (= "UUID" (->s [:uuid {:x 1}])))
    (is (= "Bool" (->s [:boolean {:x 1}])))))

(m/=> mpt-observed (m/schema [:=> [:cat [:map [:value :decimal]
                                            [:date {:optional true} :time/local-date]
                                            [:at :time/offset-date-time]]]
                                [:map [:value :decimal] [:date {:optional true} :time/local-date]]]
                               {:registry time-registry}))

(deftest test-carriers-pass-through-at-runtime
  @booted
  (testing "a mapping carries JVM date and decimal values through unchanged"
    (let [f (define! 'mpt-observed
              '(ansatz.core/defn mpt-observed [o] {:value (:value o) :date (:date o)}))
          at (OffsetDateTime/of 2026 12 4 10 0 0 0 ZoneOffset/UTC)]
      (is (= {:value 12.5M :date (LocalDate/of 2026 12 4)}
             (f {:value 12.5M :date (LocalDate/of 2026 12 4) :at at})))
      (is (= {:value 1M} (f {:value 1M :at at})) "an absent optional date stays absent"))))

(deftest test-registries-and-references
  @booted
  (testing "a Schema object built with a registry is inlined, so its references resolve"
    (let [s (m/schema [:schema {:registry {::code [:map [:code :string]]}}
                       [:map [:coding [:vector {:min 1} ::code]]]])]
      (is (re-find #"List.*MalliRec_code" (first (field-types s))))))
  (testing "a schema using registry-only types (:time/*) translates from its Schema object"
    (let [s (m/schema [:map [:start :time/local-date] [:end {:optional true} :time/local-date]]
                      {:registry time-registry})]
      (is (= ["LocalDate" "(Option.{0} LocalDate)"] (field-types s)))))
  (testing "a recursive reference carries as Opaque at the point of recursion"
    (let [s (m/schema [:schema {:registry {::node [:map [:id :string]
                                                   [:parent {:optional true} [:ref ::node]]]}}
                       ::node])]
      (is (= ["String" "(Option.{0} Opaque)"] (field-types s)))))
  (testing ":closed and other map properties do not change the record"
    (is (= (->s [:map [:a :string]]) (->s [:map {:closed true :doc/kind :record} [:a :string]])))))

(deftest test-unions
  @booted
  (testing "a primitive-tagged union types as its parsed value"
    (is (= "LocalDateTime" (->s [:or {:fhir/primitive "dateTime"} :string :time/local-date-time])))
    (is (= "Inst" (->s [:or {:fhir/primitive "instant"} :string 'inst?]))))
  (testing "a union whose branches are one type is that type"
    (is (= "String" (->s [:or :string [:string {:doc/table "t1"}] [:enum "a" "b"]]))))
  (testing "a union of different types still throws"
    (is (thrown? Exception (->s [:or :int :string])))))

(deftest test-collections-with-bounds
  @booted
  (testing "{:min …}/{:max …} on a collection is a Subtype on its length"
    (is (re-find #"^\(Subtype.*List.*String.*LE\.le.*1 \(List\.length" (->s [:vector {:min 1} :string])))
    (is (re-find #"^\(Subtype.*LE\.le.*List\.length.*2\)" (->s [:sequential {:max 2} :string])))
    (is (re-find #"And" (->s [:vector {:min 1 :max 1} :string])))
    (is (= "(List.{0} String)" (->s [:vector {:min 0} :string])) "{:min 0} is no bound"))
  (testing "a set is a Nodup refinement where List.Nodup exists, else a bounded List"
    (is (re-find (if (env/lookup (a/env) (name/from-string "List.Nodup")) #"Nodup" #"^\(Subtype.*List.*String")
                 (->s [:set {:min 1} :string]))))
  (testing "a string length bound needs String.length, which the bundled Init lacks"
    (when-not (env/lookup (a/env) (name/from-string "String.length"))
      (is (= "String" (->s [:string {:min 1}]))))))

(def ^:private Code [:map [:system {:optional true} :string] [:code :string]])

(def ^:private Reading [:map [:status :string] [:code Code]
                            [:note {:optional true} :string]])

(m/=> mpt-reading [:=> [:cat [:map [:test-code :string] [:final :boolean]
                                  [:comment {:optional true} :string]]]
                       Reading])

(m/=> mpt-bad-key [:=> [:cat :string] Code])

(m/=> mpt-missing [:=> [:cat :string] Code])

(deftest test-building-records
  @booted
  (testing "nested map literals build nested records; branches of an if each build one"
    (let [f (define! 'mpt-reading
              '(ansatz.core/defn mpt-reading [r]
                 {:status (if (:final r) "final" "preliminary")
                  :code {:system "http://example.org/codes" :code (:test-code r)}
                  :note (:comment r)}))]
      (is (= {:status "final" :code {:system "http://example.org/codes" :code "c-718"}}
             (f {:test-code "c-718" :final true})))
      (is (= {:status "preliminary" :code {:system "http://example.org/codes" :code "1"} :note "late"}
             (f {:test-code "1" :final false :comment "late"})))
      (is (m/validate Reading (f {:test-code "1" :final false})))
      (is (= 20 (:ok (am/check-verified! 'ansatz.malli-record-types-test 'mpt-reading :runs 20))))))
  (testing "a key the record does not declare is refused"
    (is (thrown? Exception
                 (define! 'mpt-bad-key '(ansatz.core/defn mpt-bad-key [c] {:code c :display c})))))
  (testing "a missing required key is refused"
    (is (thrown? Exception
                 (define! 'mpt-missing '(ansatz.core/defn mpt-missing [c] {:system c}))))))

(def ^:private Items [:map [:items [:sequential {:min 1} [:map [:a :string] [:b {:optional true} :string]]]]])

(m/=> mpt-items [:=> [:cat [:map [:x :string] [:y {:optional true} :string]]] Items])

(deftest test-list-of-record-literals
  @booted
  (testing "a vector literal at a list-of-records type builds each element as a record"
    (let [f (define! 'mpt-items
              '(ansatz.core/defn mpt-items [r] {:items [{:a "const"} {:a (:x r) :b (:y r)}]}))]
      (is (= {:items [{:a "const"} {:a "X"}]} (f {:x "X"})))
      (is (= {:items [{:a "const"} {:a "X" :b "Y"}]} (f {:x "X" :y "Y"})))
      (is (m/validate Items (f {:x "X"})))
      (is (= 20 (:ok (am/check-verified! 'ansatz.malli-record-types-test 'mpt-items :runs 20)))))))

(def ^:private OptIn [:map [:s :string] [:o {:optional true} :string] [:n :int] [:c :boolean]])

(def ^:private OptOut [:map [:x {:optional true} :string] [:i {:optional true} :int]])

(def ^:private optional-position-cases
  "Body forms for an optional output field, and their results on two inputs."
  [['mpt-op-lit '{:x "a"} [{:x "a"} {:x "a"}]]
   ['mpt-op-req '{:x (:s r)} [{:x "S"} {:x "S"}]]
   ['mpt-op-opt '{:x (:o r)} [{} {:x "O"}]]
   ['mpt-op-if-lit '{:x (if (:c r) "a" "b")} [{:x "a"} {:x "b"}]]
   ['mpt-op-if-opt '{:x (if (:c r) (:o r) nil)} [{} {}]]
   ['mpt-op-if-one-arm '{:x (if (:c r) (:s r))} [{:x "S"} {}]]
   ['mpt-op-when '{:x (when (:c r) (:s r))} [{:x "S"} {}]]
   ['mpt-op-cond '{:x (cond (:c r) "c" (= (:s r) "T") "t")} [{:x "c"} {}]]
   ['mpt-op-let '{:x (let [y (:s r)] y)} [{:x "S"} {:x "S"}]]
   ['mpt-op-if-some '{:x (if-some [y (:o r)] y "none")} [{:x "none"} {:x "O"}]]
   ['mpt-op-when-some '{:x (when-some [y (:o r)] y)} [{} {:x "O"}]]
   ['mpt-op-num '{:i 3} [{:i 3} {:i 3}]]
   ['mpt-op-num-if '{:i (if (:c r) 1 2)} [{:i 1} {:i 2}]]
   ['mpt-op-int '{:i (:n r)} [{:i 4} {:i -1}]]])

(doseq [sym (concat (map first optional-position-cases) '[mpt-op-bad mpt-op-unknown])]
  (eval `(m/=> ~sym [:=> [:cat ~OptIn] ~OptOut])))

(deftest test-optional-positions
  @booted
  (let [inputs [{:s "S" :n 4 :c true} {:s "S" :o "O" :n -1 :c false}]]
    (doseq [[sym body expected] optional-position-cases]
      (testing (pr-str body)
        (let [f (define! sym (list 'ansatz.core/defn sym '[r] body))]
          (is (= expected (mapv f inputs)))
          (is (every? (partial m/validate OptOut) (map f inputs)))
          (is (= 15 (:ok (am/check-verified! 'ansatz.malli-record-types-test sym :runs 15))))))))
  (testing "a value of another type is refused with both acceptable types named"
    (is (thrown-with-msg? Exception #"optional position has type Int"
                          (try (define! 'mpt-op-bad '(ansatz.core/defn mpt-op-bad [r] {:x (:n r)}))
                               (catch Exception e (throw (or (ex-cause e) e)))))))
  (testing "an error inside the value is the error reported, not a retry's"
    (is (thrown-with-msg? Exception #"mpt-no-such-fn"
                          (try (define! 'mpt-op-unknown
                                 '(ansatz.core/defn mpt-op-unknown [r] {:x (mpt-no-such-fn r)}))
                               (catch Exception e (throw (or (ex-cause e) e))))))))

(def ^:private MaybeRec [:map [:k {:optional true} [:maybe :string]]])

(m/=> mpt-maybe-pass [:=> [:cat MaybeRec] MaybeRec])

(m/=> mpt-maybe-default [:=> [:cat MaybeRec] :string])

(deftest test-maybe-under-optional
  @booted
  (testing "[:maybe T] under {:optional true} is one Option: absent and nil read the same"
    (is (= ["(Option.{0} String)"] (field-types MaybeRec))))
  (testing "it passes through, and a nil value comes out as an absent key"
    (let [f (define! 'mpt-maybe-pass '(ansatz.core/defn mpt-maybe-pass [r] {:k (:k r)}))]
      (is (= [{} {} {:k "a"}] (mapv f [{} {:k nil} {:k "a"}])))
      (is (= 25 (:ok (am/check-verified! 'ansatz.malli-record-types-test 'mpt-maybe-pass :runs 25))))))
  (testing "a default applies to both"
    (let [f (define! 'mpt-maybe-default '(ansatz.core/defn mpt-maybe-default [r] (:k r "d")))]
      (is (= ["d" "d" "a"] (mapv f [{} {:k nil} {:k "a"}]))))))

(def ^:private Item [:map [:a :string] [:b {:optional true} :string]])

(def ^:private ItemsIn [:map [:items [:vector Item]] [:extra {:optional true} [:vector Item]]])

(def ^:private ItemsOut [:map [:first {:optional true} Item] [:items [:vector Item]]
                         [:extra {:optional true} [:vector Item]]])

(m/=> mpt-items-pass [:=> [:cat ItemsIn] ItemsOut])

(deftest test-optional-keys-in-records-in-lists
  @booted
  (testing "records with optional keys inside lists pass through; the differential lane
            generates absent keys at every level"
    (let [f (define! 'mpt-items-pass
              '(ansatz.core/defn mpt-items-pass [r]
                 {:first (List.head? (:items r)) :items (:items r) :extra (:extra r)}))]
      (is (= {:first {:a "x"} :items [{:a "x"} {:a "y" :b "z"}]}
             (f {:items [{:a "x"} {:a "y" :b "z"}]})))
      (is (= {:items []} (f {:items []})))
      (is (m/validate ItemsOut (f {:items [{:a "x"}] :extra [{:a "e" :b "f"}]})))
      (is (= 30 (:ok (am/check-verified! 'ansatz.malli-record-types-test 'mpt-items-pass :runs 30)))))))

(def ^:private BIn [:map [:ys [:vector :string]] [:ne [:vector {:min 1} :string]]
                    [:oy {:optional true} [:vector :string]]])

(def ^:private BOut [:map [:req [:vector {:min 1} :string]]
                     [:opt {:optional true} [:vector {:min 1} :string]]
                     [:two {:optional true} [:vector {:max 2} :string]]])

(def ^:private bounded-cases
  [['mpt-b-lit '{:req ["a"]}]
   ['mpt-b-pass '{:req (:ne r) :opt (:ne r)}]
   ['mpt-b-computed-optional '{:req ["k"] :opt (:ys r) :two (:ys r)}]
   ['mpt-b-optional-input '{:req ["k"] :opt (:oy r)}]
   ['mpt-b-empty-literal '{:req ["k"] :opt []}]
   ['mpt-b-branches '{:req ["k"] :opt (if (List.isEmpty (:ys r)) (:ne r) (:ys r))}]
   ['mpt-b-read '{:req ["k"] :opt (if-some [h (List.head? (:ne r))] [h] nil)}]])

(doseq [sym (concat (map first bounded-cases) '[mpt-b-required-computed mpt-b-required-empty])]
  (eval `(m/=> ~sym [:=> [:cat ~BIn] ~BOut])))

(deftest test-bounded-collections
  @booted
  (let [fs (into {} (map (fn [[sym body]] [sym (define! sym (list 'ansatz.core/defn sym '[r] body))]))
                 bounded-cases)
        empty-in {:ys [] :ne ["n"]}
        three-in {:ys ["a" "b" "c"] :ne ["n" "m"] :oy []}
        one-in {:ys ["a"] :ne ["n"] :oy ["o"]}]
    (testing "a literal carries its bound by evaluation"
      (is (= {:req ["a"]} ((fs 'mpt-b-lit) empty-in))))
    (testing "a bounded input passes through to a bounded output"
      (is (= {:req ["n" "m"] :opt ["n" "m"]} ((fs 'mpt-b-pass) three-in))))
    (testing "a computed list at an optional bounded field is checked: outside the bound it is absent"
      (is (= {:req ["k"] :two []} ((fs 'mpt-b-computed-optional) empty-in)) "empty: no :opt (min 1)")
      (is (= {:req ["k"] :opt ["a" "b" "c"]} ((fs 'mpt-b-computed-optional) three-in)) "three: no :two (max 2)")
      (is (= {:req ["k"] :opt ["a"] :two ["a"]} ((fs 'mpt-b-computed-optional) one-in))))
    (testing "an optional unbounded input is checked through Option.bind"
      (is (= [{:req ["k"]} {:req ["k"]} {:req ["k"] :opt ["o"]}]
             (mapv (fs 'mpt-b-optional-input) [empty-in three-in one-in]))))
    (testing "an empty literal at an optional {:min 1} field is absent"
      (is (= {:req ["k"]} ((fs 'mpt-b-empty-literal) one-in))))
    (testing "branches of either kind meet at the bounded type"
      (is (= {:req ["k"] :opt ["n"]} ((fs 'mpt-b-branches) empty-in))))
    (testing "a bounded value reads as its list where a list is expected"
      (is (= {:req ["k"] :opt ["n"]} ((fs 'mpt-b-read) three-in))))
    (testing "outputs validate against the schema, [:vector] fields as vectors"
      (doseq [[sym] bounded-cases, x [empty-in three-in one-in]]
        (is (m/validate BOut ((fs sym) x)) (str sym " " x))))
    (testing "the differential lane generates within the bounds and agrees with the kernel"
      (doseq [[sym] bounded-cases]
        (is (= 20 (:ok (am/check-verified! 'ansatz.malli-record-types-test sym :runs 20))) (str sym)))))
  (testing "a required bounded field refuses what it cannot prove"
    (is (thrown-with-msg? Exception #"has no proof of its bound"
                          (try (define! 'mpt-b-required-computed
                                 '(ansatz.core/defn mpt-b-required-computed [r] {:req (:ys r)}))
                               (catch Exception e (throw (or (ex-cause e) e))))))
    (is (thrown-with-msg? Exception #"The literal \[\] does not satisfy"
                          (try (define! 'mpt-b-required-empty
                                 '(ansatz.core/defn mpt-b-required-empty [r] {:req []}))
                               (catch Exception e (throw (or (ex-cause e) e))))))))

(def ^:private CollOut [:map [:v [:vector :string]] [:st {:optional true} [:set :string]]
                        [:sq [:sequential :string]]])

(m/=> mpt-collection-kinds [:=> [:cat [:map [:ys [:vector :string]]]] CollOut])

(deftest test-built-collections-match-their-schema
  @booted
  (testing "a built [:vector] is a vector and a built [:set] a set; [:sequential] accepts the seq"
    (let [f (define! 'mpt-collection-kinds
              '(ansatz.core/defn mpt-collection-kinds [r] {:v ["a" "b"] :st (:ys r) :sq ["c"]}))
          out (f {:ys ["x" "y" "x"]})]
      (is (vector? (:v out)))
      (is (= #{"x" "y"} (:st out)))
      (is (m/validate CollOut out))
      (is (= 25 (:ok (am/check-verified! 'ansatz.malli-record-types-test 'mpt-collection-kinds :runs 25)))))))

(def ^:private IntIn [:map [:n [:int {:min 1}]] [:on {:optional true} [:int {:min 1 :max 9}]]
                      [:z {:optional true} [:int {:min -5 :max 5}]] [:k :int]])

(def ^:private IntOut [:map [:a {:optional true} [:int {:min 1 :max 9}]] [:b [:int {:min 1}]]
                       [:z {:optional true} [:int {:min -5 :max 5}]]])

(def ^:private bounded-int-cases
  [['mpt-i-pass '{:a (:on r) :b (:n r) :z (:z r)} [{:b 1} {:a 2 :b 9 :z -1}]]
   ['mpt-i-literal '{:a 3 :b 5 :z -2} [{:a 3 :b 5 :z -2} {:a 3 :b 5 :z -2}]]
   ['mpt-i-default '{:b (:n r) :a (:on r 4)} [{:a 4 :b 1} {:a 2 :b 9}]]
   ['mpt-i-computed '{:b (:n r) :a (+ (:n r) 1) :z (:k r)} [{:a 2 :b 1 :z 3} {:b 9}]]])

(doseq [sym (concat (map first bounded-int-cases) '[mpt-i-bad-literal mpt-i-int-into-nat])]
  (eval `(m/=> ~sym [:=> [:cat ~IntIn] ~IntOut])))

(deftest test-bounded-ints-under-optional-keys
  @booted
  (let [inputs [{:n 1 :k 3} {:n 9 :on 2 :z -1 :k -7}]]
    (doseq [[sym body expected] bounded-int-cases]
      (testing (pr-str body)
        (let [f (define! sym (list 'ansatz.core/defn sym '[r] body))]
          (is (= expected (mapv f inputs)))
          (is (every? (partial m/validate IntOut) (map f inputs)))))))
  (testing "a computed value outside an optional field's range is absent"
    (is (= {:b 9} ((deref (ns-resolve 'ansatz.malli-record-types-test 'mpt-i-computed)) {:n 9 :k 6}))))
  (testing "a literal outside the range, and an Int at a Nat range, are refused"
    (is (thrown-with-msg? Exception #"The literal 7 does not satisfy"
                          (try (define! 'mpt-i-bad-literal
                                 '(ansatz.core/defn mpt-i-bad-literal [r] {:b 1 :z 7}))
                               (catch Exception e (throw (or (ex-cause e) e))))))
    (is (thrown-with-msg? Exception #"optional position has type Int"
                          (try (define! 'mpt-i-int-into-nat
                                 '(ansatz.core/defn mpt-i-int-into-nat [r] {:b 1 :a (:k r)}))
                               (catch Exception e (throw (or (ex-cause e) e))))))))

(def ^:private WIn [:map [:ys [:vector :string]] [:ne [:vector {:min 1} :string]]
                    [:one {:optional true} [:vector {:min 1} :string]]])

(def ^:private WOut [:map [:pr [:vector :string]] [:plain {:optional true} [:vector :string]]])

(def ^:private widening-cases
  [['mpt-w-required '{:pr (:ne r)} [{:pr ["n"]} {:pr ["n" "m"]}]]
   ['mpt-w-optional '{:pr [] :plain (:ne r)} [{:pr [] :plain ["n"]} {:pr [] :plain ["n" "m"]}]]
   ['mpt-w-optional-optional '{:pr [] :plain (:one r)} [{:pr []} {:pr [] :plain ["o"]}]]
   ['mpt-w-empty '{:pr (List.filter (fn [s :- String] (= s "zz")) (:ys r)) :plain []}
    [{:pr [] :plain []} {:pr [] :plain []}]]])

(doseq [[sym] widening-cases] (eval `(m/=> ~sym [:=> [:cat ~WIn] ~WOut])))

(deftest test-bounded-into-unbounded-and-empty-collections
  @booted
  (let [inputs [{:ys ["a"] :ne ["n"]} {:ys [] :ne ["n" "m"] :one ["o"]}]]
    (doseq [[sym body expected] widening-cases]
      (testing (str "a bounded value reads as its list at an unbounded field; an empty list is []: "
                    (pr-str body))
        (let [f (define! sym (list 'ansatz.core/defn sym '[r] body))]
          (is (= expected (mapv f inputs)))
          (is (every? (partial m/validate WOut) (map f inputs)))
          (is (= 20 (:ok (am/check-verified! 'ansatz.malli-record-types-test sym :runs 20)))))))))

(def ^:private RequiredMaybe [:map [:k [:maybe :string]]])

(def ^:private required-maybe-cases
  [['mpt-rm-literal '{:k "a"} [{:k "a"} {:k "a"}]]
   ['mpt-rm-nil '{:k nil} [{:k nil} {:k nil}]]
   ['mpt-rm-pass '{:k (:o r)} [{:k nil} {:k "o"}]]
   ['mpt-rm-when '{:k (when (:c r) "w")} [{:k "w"} {:k nil}]]])

(doseq [[sym] required-maybe-cases]
  (eval `(m/=> ~sym [:=> [:cat [:map [:o {:optional true} :string] [:c :boolean]]] ~RequiredMaybe])))

(deftest test-required-maybe-keys
  @booted
  (testing "a required [:maybe T] key takes what an optional key takes, and keeps :k nil"
    (doseq [[sym body expected] required-maybe-cases]
      (let [f (define! sym (list 'ansatz.core/defn sym '[r] body))]
        (is (= expected (mapv f [{:c true} {:o "o" :c false}])) (pr-str body))
        (is (= 20 (:ok (am/check-verified! 'ansatz.malli-record-types-test sym :runs 20))))))))

(deftest test-scalars-with-properties
  @booted
  (testing "a scalar written with properties translates like the bare tag"
    (is (= "Unit" (->s [:nil {:doc/kind "null"}])))
    (is (= "Opaque" (->s [:any {:doc/kind "any"}])))
    (is (= "Bool" (->s [:boolean {:x 1}])))
    (is (= "Opaque" (->s [:keyword {:x 1}])))))

(def ^:private Pair [:map [:a :string] [:b :int]])

(def ^:private Nest [:map [:p Pair] [:tag :string]])

(m/=> mpt-pair [:=> [:cat :string] Pair])

(m/=> mpt-nest [:=> [:cat :string] Nest])

(m/=> mpt-pairs [:=> [:cat :string] [:vector Pair]])

(m/=> mpt-pair-extra [:=> [:cat :string] Pair])

(m/=> mpt-pair-short [:=> [:cat :string] Pair])

(defn- refused-with?
  "Whether evaluating thunk throws with `re` in the message of the exception or any cause."
  [re thunk]
  (try (thunk) false
       (catch Throwable t
         (boolean (some #(re-find re (str (ex-message %))) (take-while some? (iterate ex-cause t)))))))

(deftest test-map-literals
  @booted
  (testing "a map literal at a record type builds the record"
    (let [f (define! 'mpt-pair '(ansatz.core/defn mpt-pair [s] {:a s :b 1}))]
      (is (= {:a "x" :b 1} (f "x")))))
  (testing "nested map literals build nested records"
    (let [f (define! 'mpt-nest '(ansatz.core/defn mpt-nest [s] {:p {:a s :b 2} :tag "t"}))]
      (is (= {:p {:a "x" :b 2} :tag "t"} (f "x")))))
  (testing "a vector literal at a list-of-records type builds each element"
    (let [f (define! 'mpt-pairs '(ansatz.core/defn mpt-pairs [s] [{:a s :b 1} {:a "y" :b 2}]))]
      (is (= [{:a "x" :b 1} {:a "y" :b 2}] (vec (f "x"))))))
  (testing "a key the record does not declare is refused"
    (is (refused-with? #"does not declare"
                       #(define! 'mpt-pair-extra '(ansatz.core/defn mpt-pair-extra [s] {:a s :b 1 :c 2})))))
  (testing "a missing key is refused"
    (is (refused-with? #"leaves out the required key"
                       #(define! 'mpt-pair-short '(ansatz.core/defn mpt-pair-short [s] {:a s}))))))

(m/=> mpt-uuid [:=> [:cat [:map [:id :uuid] [:label :string]]] :uuid])

(deftest test-uuid-carrier
  @booted
  (testing ":uuid and uuid? are the UUID carrier"
    (is (= "UUID" (->s :uuid)))
    (is (= "UUID" (->s 'uuid?))))
  (testing "a UUID passes through an a/defn unchanged"
    (let [f (define! 'mpt-uuid '(ansatz.core/defn mpt-uuid [r] (:id r)))
          id (java.util.UUID/randomUUID)]
      (is (= id (f {:id id :label "x"}))))))

;; §3.3 Numbers — the tower, overflow, promotion, division, boxed vs primitive paths, printing.

{:section "3.3 long arithmetic within ±2^53" :predict :S}
{:id :num/small-arith :form [(+ 1 2) (- 5 7) (* 6 7) (inc 41) (dec 0) (+) (*) (- 3) (+ 1 2 3 4)]}
{:id :num/quot-rem-mod :form [(quot 7 2) (quot -7 2) (rem 7 2) (rem -7 2) (mod -7 2) (mod 7 -2) (mod -7 -2)]}
{:id :num/max-min :form [(max 1 3 2) (min 1 3 2) (abs -5)]}
{:id :num/predicates :form [(zero? 0) (pos? 1) (neg? -1) (even? 4) (odd? 3) (number? 1) (integer? 1) (int? 1) (nat-int? 0) (pos-int? 0)]}
{:id :num/compare-chain :form [(< 1 2 3) (< 1 3 2) (<= 1 1 2) (> 3 2 1) (>= 1 1 1) (== 1 1 1) (< 1)]}

{:section "3.3 beyond 2^53" :predict :H}
{:id :num/add-beyond-2-53 :form (+ 9007199254740992 1)}
{:id :num/literal-beyond-2-53 :form [9007199254740993 (= 9007199254740993 9007199254740992)]}
{:id :num/long-max-literal :form 9223372036854775807}
{:id :num/inc-to-2-62 :form (* 4611686018427387904 1)}

{:section "3.3 overflow" :predict :H}
{:id :ovf/inc-long-max :form (inc 9223372036854775807)}
{:id :ovf/add-boxed :form ((identity +) 9223372036854775807 1)}
{:id :ovf/mul :form (* 4611686018427387904 2)}
{:id :ovf/mul-boxed :form ((identity *) 4611686018427387904 2)}
{:id :ovf/neg-min :form (- -9223372036854775808)}
{:id :ovf/dec-min :form (dec -9223372036854775808)}
{:id :ovf/sub-min-prim :note "primitive minus(long,long) = Math.subtractExact: -1 - MIN = MAX fits" :form (- -1 -9223372036854775808)}
{:id :ovf/sub-min-boxed :note "boxed minus negates the second operand first (CljM clj_model.clj:241)" :predict :U :form ((identity -) -1 -9223372036854775808)}
{:id :ovf/promoting :form [(+' 9223372036854775807 1) (*' 4611686018427387904 2) (inc' 9223372036854775807) (dec' -9223372036854775808)]}
{:id :ovf/unchecked :form [(unchecked-add 9223372036854775807 1) (unchecked-multiply 4611686018427387904 2) (unchecked-inc 9223372036854775807) (unchecked-negate -9223372036854775808)]}
{:id :ovf/abs-min :form (abs -9223372036854775808)}
{:id :ovf/loop-doubling :form ((fn [n acc] (if (pos? n) (recur (dec n) (* acc 2)) acc)) 64 1)}
{:id :ovf/reduce-plus :form (reduce + [9223372036854775807 1])}

{:section "3.3 / on integers" :predict :H}
{:id :div/ratio :form [(/ 1 2) (/ 4 2) (/ 1 3) (/ -6 4) (/ 2)]}
{:id :div/ratio-arith :form [(+ 1/2 1/2) (* 1/3 3) (+ 1/3 0.5) (numerator (/ 6 4)) (denominator (/ 6 4))]}
{:id :div/ratio-predicates :form [(ratio? (/ 1 2)) (rational? (/ 1 2)) (integer? (/ 4 2)) (rational? 0.5)]}
{:id :div/quot-double :form [(quot 7.5 2) (rem 7.5 2) (mod -7.5 2) (quot 7 2.0)]}

{:section "3.3 division by zero" :predict :H}
{:id :div0/long :form (/ 1 0)}
{:id :div0/double-num :form (/ 1.0 0)}
{:id :div0/long-den-double :form (/ 1 0.0)}
{:id :div0/both-double-literals :predict :U :form (/ 1.0 0.0)}
{:id :div0/let-double-local :predict :U :note "the report's primitive-inference case" :form (let [x 1.0] (/ x 0.0))}
{:id :div0/identity-boxed :predict :U :form (/ (identity 1.0) 0.0)}
{:id :div0/let-boxed-local :predict :U :form (let [x (identity 1.0)] (/ x 0.0))}
{:id :div0/fn-arg :predict :U :form ((fn [x] (/ x 0.0)) 1.0)}
{:id :div0/fn-hinted-double :predict :U :form ((fn [^double x] (/ x 0.0)) 1.0)}
{:id :div0/zero-over-zero :predict :U :form [(let [x 0.0] (/ x x))]}
{:id :div0/boxed-fn :form ((identity /) 1.0 0.0)}
{:id :div0/neg-zero :predict :U :form (let [x 1.0] (/ x -0.0))}
{:id :div0/quot-rem-mod :form [(quot 1 0)]}
{:id :div0/rem :form (rem 1 0)}
{:id :div0/mod :form (mod 1 0)}
{:id :div0/zero-zero-long :form (/ 0 0)}
{:id :div0/ratio-zero :form (/ 1/2 0)}

{:section "3.3 BigInt, Ratio, BigDecimal" :predict :H}
{:id :big/bigint-literal :form [1N (+ 1N 1) (* 1N 2.0) (= 1N 1) (class-tag 1N)] :setup [(defn class-tag [x] (cond (int? x) :int (integer? x) :integer (float? x) :float :else :other))]}
{:id :big/bigint-promote-back :form [(+ 9223372036854775807N 1) (- 9223372036854775808N 1) (integer? (- 9223372036854775808N 1)) (int? (- 9223372036854775808N 1))]}
{:id :big/bigint-fn :form [(bigint 5) (biginteger 5) (bigint 1.5)]}
{:id :big/ratio-literal :form [1/2 -3/6 4/2 (+ 1/2 1)]}
{:id :big/bigdec :form [1.5M (+ 0.1M 0.2M) (* 1.5M 2) (+ 1.5M 1.0) (bigdec 1) (decimal? 1.5M)]}
{:id :big/bigdec-divide :form (/ 1M 3M)}
{:id :big/literal-reads :form [(type-tag 9223372036854775808) (type-tag 0x10) (type-tag 1e3)] :setup [(defn type-tag [x] [(int? x) (integer? x) (float? x) (str x)])]}

{:section "3.3 IEEE double arithmetic" :predict :S}
{:id :dbl/arith :form [(+ 0.1 0.2) (* 1.1 1.1) (- 0.3 0.1) (/ 1.0 3.0) (Math/sqrt 2.0)]}
{:id :dbl/integral-results :predict :H :form [(* 1.5 2) (+ 0.5 0.5) (/ 4.0 2) 1.0 -0.0 100.0]}
{:id :dbl/extremes :form [1.7976931348623157E308 4.9E-324 (* 2 1.7976931348623157E308) 1e21 1e-7 123456789.125]}
{:id :dbl/compare :form [(< 0.1 0.2) (= 0.1 0.1) (= (+ 0.1 0.2) 0.3) (< ##-Inf 0 ##Inf)]}
{:id :dbl/predicates :predict nil :form [(float? 1.0) (double? 1.0) (integer? 1.0) (int? 1.0) (float? 1) (number? ##NaN) (NaN? ##NaN) (infinite? ##Inf)]}
{:id :dbl/math-interop :form [(Math/abs -1.5) (Math/floor 1.5) (Math/round 2.5) (Math/pow 2 10) (Math/max 1 2)]}

{:section "3.3 number printing" :predict :H}
{:id :print/str-doubles :form [(str 1.0) (str 3.0) (str 0.1) (str 100.0) (str 1e21) (str 1e-7) (str -0.0) (str 1.5)]}
{:id :print/pr-doubles :form [(pr-str 1.0) (pr-str ##Inf) (pr-str ##-Inf) (pr-str ##NaN) (str ##Inf) (str ##NaN)]}
{:id :print/str-big :form [(str 1N) (pr-str 1N) (str 1/2) (pr-str 1/2) (str 1.5M) (pr-str 1.5M)]}
{:id :print/str-long :predict nil :form [(str 42) (str -7) (pr-str 123456789)]}

{:section "3.3 ill-typed arithmetic" :predict :H}
{:id :bad/plus-string :form (+ "a" 1)}
{:id :bad/plus-nil :form (+ nil 1)}
{:id :bad/plus-nil-right :form (+ 1 nil)}
{:id :bad/inc-nil :form (inc nil)}
{:id :bad/unary-plus-nil :note "(+ x) casts x to Number (CljM contract)" :form (+ nil)}
{:id :bad/plus-keyword :form (+ 1 :a)}
{:id :bad/plus-vector :form (+ [] 1)}
{:id :bad/plus-bool :form (+ true 1)}
{:id :bad/times-string :form (* "2" 3)}
{:id :bad/neg-string :form (- "5")}
{:id :bad/lt-string :form (< 1 "a")}
{:id :bad/lt-strings :form (< "a" "b")}
{:id :bad/lt-short-circuit :form (< 1 0 "x")}
{:id :bad/even-double :form (even? 2.0)}
{:id :bad/odd-ratio :form (odd? 1.5)}
{:id :bad/zero-nil :form (zero? nil)}

{:section "3.3 casts and bit operations" :predict nil}
{:id :cast/int-long :form [(int 1.9) (int -1.9) (long 1.9) (long -1.9) (double 1) (int \a)]}
{:id :cast/int-out-of-range :form (int 2147483648)}
{:id :cast/long-out-of-range :form (long 1e19)}
{:id :cast/unchecked-int :form (unchecked-int 2147483648)}
{:id :cast/float :form [(float 1.1) (double (float 1.1))]}
{:id :cast/char :form [(char 97) (char 128512)]}
{:id :bit/small :predict nil :form [(bit-and 12 10) (bit-or 12 10) (bit-xor 12 10) (bit-not 0) (bit-shift-left 1 4) (bit-shift-right 16 2)]}
{:id :bit/wide :form [(bit-shift-left 1 40) (bit-shift-left 1 63) (bit-shift-left 1 64) (bit-and -1 4294967295) (bit-shift-right -1 1) (unsigned-bit-shift-right -1 60)]}
{:id :parse/fns :form [(parse-long "12") (parse-long "9223372036854775808") (parse-long "1.5") (parse-double "1e3") (parse-double "x") (parse-boolean "true") (parse-boolean "1")]}

{:section "3.3 numeric literal reading (L1)" :predict nil}
{:id :read/ratio :predict :H :src "1/2"}
{:id :read/ratio-neg :predict :H :src "-3/6"}
{:id :read/hex :predict nil :src "0x1F"}
{:id :read/octal :src "017"}
{:id :read/radix :src "[2r101 36rZZ]"}
{:id :read/exp :predict nil :src "[1e3 1E3 1.5e-3 1.0e+2]"}
{:id :read/bigint-suffix :predict :H :src "1N"}
{:id :read/bigdec-suffix :predict :H :src "1.5M"}
{:id :read/huge-integer :predict :H :src "9223372036854775808"}
{:id :read/symbolic :predict nil :src "[##Inf ##-Inf]"}
{:id :read/plus-sign :src "[+1 +1.5]"}
{:id :read/leading-zero-double :src "[00.5 01.5]"}

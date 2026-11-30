(ns clj-datalog.compare
  "Pure Sans-IO `.cljc` Canonical Value Normalization & Bit-Identical Cross-Runtime
   Total Comparator (`HIVE-BIP-002` §2.1).

   Type rank order (identical across JVM and CLJS, zero `CompareError`):
   0: nil
   1: boolean (false < true)
   2: number (canonicalized: finite integrals in [-2^53, +2^53] as integer, else IEEE-754 double)
   3: string (UTF-8 unsigned bytewise order, NOT UTF-16 code-unit order)
   4: keyword (UTF-8 namespace, then UTF-8 name)
   5: symbol (UTF-8 namespace, then UTF-8 name)
   6: bytes (`byte[]` on JVM / `Uint8Array` on CLJS, unsigned 0..255 bytewise)
   7: vector (elementwise recursive lexicographic, then length)"
  (:refer-clojure :exclude [bytes?]))

(def ^:const MAX-SAFE-INTEGER
  "Maximum IEEE-754 exact safe integer (+2^53)."
  9007199254740992)

(def ^:const MIN-SAFE-INTEGER
  "Minimum IEEE-754 exact safe integer (-2^53)."
  -9007199254740992)

(def ^:const MAX-SENTINEL
  "Upper-bound range-scan sentinel sorting strictly after every valid datom value."
  ::max-sentinel)

(defn bytes?
  "Cross-platform predicate for raw byte arrays (`byte[]` on JVM, `Uint8Array` on CLJS)."
  [x]
  #?(:clj (instance? (Class/forName "[B") x)
     :cljs (instance? js/Uint8Array x)))

(defn copy-bytes
  "BIP-028 buffer hygiene: returns an independent exact-size copy so long-lived
   datoms never retain `.subarray` or Node `Buffer.prototype.slice` slab views."
  [x]
  #?(:clj
     (let [^bytes src x
           n (alength src)
           out (byte-array n)]
       (System/arraycopy src 0 out 0 n)
       out)
     :cljs
     (let [n (.-byteLength x)
           out (js/Uint8Array. n)]
       (.set out x)
       out)))

(defn canonicalize-number
  "Normalizes a number per HIVE-BIP-002 §2.1:
   - Rejects `NaN`, `±Infinity`, and integers outside `[-2^53, +2^53]` with `:non-canonical-number`.
   - Normalizes finite integral values within `[-2^53, +2^53]` (including `-0.0` and `1.0`) to integer.
   - Returns `{:ok? true :value v}` or `{:ok? false :error :non-canonical-number}`."
  [n]
  (if-not (number? n)
    {:ok? false :error :non-canonical-number}
    #?(:clj
       (cond
         (or (instance? Double n) (instance? Float n))
         (let [d (double n)]
           (if (or (Double/isNaN d) (Double/isInfinite d))
             {:ok? false :error :non-canonical-number}
             (if (and (== d (Math/rint d))
                      (<= (double MIN-SAFE-INTEGER) d)
                      (<= d (double MAX-SAFE-INTEGER)))
               {:ok? true :value (long d)}
               {:ok? true :value d})))

         (integer? n)
         (if (and (<= MIN-SAFE-INTEGER n) (<= n MAX-SAFE-INTEGER))
           {:ok? true :value (long n)}
           {:ok? false :error :non-canonical-number})

         :else
         (let [d (double n)]
           (if (or (Double/isNaN d) (Double/isInfinite d))
             {:ok? false :error :non-canonical-number}
             {:ok? true :value d})))
       :cljs
       (if-not (js/Number.isFinite n)
         {:ok? false :error :non-canonical-number}
         (let [z (if (== n 0) 0 n)]
           (if (js/Number.isInteger z)
             (if (and (<= MIN-SAFE-INTEGER z) (<= z MAX-SAFE-INTEGER))
               {:ok? true :value z}
               {:ok? false :error :non-canonical-number})
             {:ok? true :value z}))))))

(defn- str->utf8-bytes
  [^String s]
  #?(:clj (.getBytes s java.nio.charset.StandardCharsets/UTF_8)
     :cljs (.encode (js/TextEncoder.) s)))

(defn compare-bytes
  "Unsigned bytewise lexicographic comparison (`0..255`), identical on JVM & CLJS."
  [a b]
  #?(:clj
     (let [^bytes ba a
           ^bytes bb b
           na (alength ba)
           nb (alength bb)
           lim (min na nb)]
       (loop [i 0]
         (if (< i lim)
           (let [va (bit-and (int (aget ba i)) 0xFF)
                 vb (bit-and (int (aget bb i)) 0xFF)]
             (if (== va vb)
               (recur (inc i))
               (if (< va vb) -1 1)))
           (cond (< na nb) -1 (> na nb) 1 :else 0))))
     :cljs
     (let [na (.-byteLength a)
           nb (.-byteLength b)
           lim (min na nb)]
       (loop [i 0]
         (if (< i lim)
           (let [va (aget a i)
                 vb (aget b i)]
             (if (== va vb)
               (recur (inc i))
               (if (< va vb) -1 1)))
           (cond (< na nb) -1 (> na nb) 1 :else 0))))))

(defn compare-utf8-strings
  "UTF-8 unsigned bytewise string comparator (identical across JVM & CLJS, unlike UTF-16)."
  [a b]
  (if (= a b)
    0
    (compare-bytes (str->utf8-bytes a) (str->utf8-bytes b))))

(defn type-rank
  "Deterministic type rank (0..7, plus 9 for `MAX-SENTINEL`) for total ordering across heterogeneous datom values."
  [x]
  (cond
    (nil? x) 0
    (= x MAX-SENTINEL) 9
    (boolean? x) 1
    (number? x) 2
    (string? x) 3
    (keyword? x) 4
    (symbol? x) 5
    (bytes? x) 6
    (vector? x) 7
    :else 8))

(defn compare-values
  "Pure bit-identical cross-runtime total comparator returning `-1`, `0`, or `1`."
  [a b]
  (let [ra (type-rank a)
        rb (type-rank b)]
    (if (not= ra rb)
      (if (< ra rb) -1 1)
      (case ra
        0 0
        1 (cond (= a b) 0 (false? a) -1 :else 1)
        2 (let [da (double a)
                db (double b)]
            (cond (< da db) -1 (> da db) 1 :else 0))
        3 (compare-utf8-strings a b)
        4 (let [na (namespace a)
                nb (namespace b)
                nc (cond
                     (= na nb) 0
                     (nil? na) -1
                     (nil? nb) 1
                     :else (compare-utf8-strings na nb))]
            (if (zero? nc)
              (compare-utf8-strings (name a) (name b))
              nc))
        5 (let [na (namespace a)
                nb (namespace b)
                nc (cond
                     (= na nb) 0
                     (nil? na) -1
                     (nil? nb) 1
                     :else (compare-utf8-strings na nb))]
            (if (zero? nc)
              (compare-utf8-strings (name a) (name b))
              nc))
        6 (compare-bytes a b)
        7 (let [na (count a)
                nb (count b)
                lim (min na nb)]
            (loop [i 0]
              (if (< i lim)
                (let [c (compare-values (nth a i) (nth b i))]
                  (if (zero? c)
                    (recur (inc i))
                    c))
                (cond (< na nb) -1 (> na nb) 1 :else 0))))
        9 0
        (compare-utf8-strings (pr-str a) (pr-str b))))))

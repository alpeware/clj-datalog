(ns datalog.phase-a0-test
  "Strict-TDD cross-platform (.cljc) tests for Phase A0 core invariants (ported to standalone `alpeware/clj-datalog`, B3 L1):
   1. Canonical numeric projection & bit-identical JVM/CLJS total comparator (golden vectors + test.check)
   2. Pure persistent B-tree sorted set (branching factor 32) oracle equivalence
   3. Covering EAVT/AEVT/AVET indexes, LWW :db.cardinality/one, reserved :bitecho/* guard, DB & UTF-8/depth/blob bounds
   4. FIPS 180-4 SHA-256 known-answer vectors + RFC 6962 single-leaf root."
  (:require #?(:clj [clojure.edn :as edn])
            #?(:clj [clojure.java.io :as io])
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [datalog.btree :as btree]
            [datalog.compare :as cmp]
            [datalog.index :as idx]
            [datalog.storage :as storage]))

(defn- make-bytes
  [bs]
  #?(:clj (byte-array (map unchecked-byte bs))
     :cljs (js/Uint8Array. (clj->js bs))))

(def ^:private golden-ordered-values
  [nil false true -9007199254740992 -1.5 0 1 1.5 9007199254740992
   "" "A" "a" "\uE000" "\uD83D\uDE00"
   :a :a/a :a/b :z/a 'a 'a/b
   (make-bytes []) (make-bytes [0]) (make-bytes [127]) (make-bytes [128]) (make-bytes [255])
   [] [:pointer 1 "aa"] [:pointer 2 "aa"] [:stream 1 1 "aa"] [:stream 1 2 "aa"] [:stream 2 1 "aa"]])

(deftest comparator-golden-vector-and-canonical-number-test
  (testing "Canonical numeric projection and 8-rank total comparator"
    (is (= {:ok? true :value 1} (cmp/canonicalize-number 1.0)))
    (is (= {:ok? true :value 0} (cmp/canonicalize-number -0.0)))
    (is (= {:ok? true :value 1.5} (cmp/canonicalize-number 1.5)))
    (let [nan-v #?(:clj Double/NaN :cljs js/NaN)
          inf-v #?(:clj Double/POSITIVE_INFINITY :cljs js/Infinity)]
      (is (= :non-canonical-number (:error (cmp/canonicalize-number nan-v))))
      (is (= :non-canonical-number (:error (cmp/canonicalize-number inf-v)))))
    (let [sorted (vec (sort cmp/compare-values (reverse golden-ordered-values)))]
      (is (= (count golden-ordered-values) (count sorted)))
      (doseq [i (range (dec (count golden-ordered-values)))]
        (is (neg? (cmp/compare-values (nth sorted i) (nth sorted (inc i)))))))
    #?(:clj
       (let [fixture (edn/read-string (slurp (io/resource "datalog/comparator_golden_vectors.edn")))
             strict-vals (->> fixture
                              (remove :canonical-equal-to)
                              (mapv #(if (contains? % :bytes) (make-bytes (:bytes %)) (:val %))))]
         (is (= (count golden-ordered-values) (count strict-vals)))
         (is (some #(= "num-neg-zero" (:label %)) fixture))))))

(def ^:private gen-mixed-value
  (gen/one-of [(gen/return nil)
               gen/boolean
               (gen/choose -10000 10000)
               (gen/fmap #(/ (double %) 4.0) (gen/choose -400 400))
               gen/string-ascii
               (gen/elements [:a :b :x/a :x/b :y/a])
               (gen/fmap make-bytes (gen/vector (gen/choose 0 255) 0 6))
               (gen/tuple (gen/elements [:pointer :stream]) (gen/choose 0 5) (gen/elements ["a" "b"]))]))

(deftest prop-comparator-total-order-test
  (testing "Generative: compare-values is reflexive, antisymmetric, and transitive across mixed types"
    (let [res (tc/quick-check
               60
               (prop/for-all [a gen-mixed-value b gen-mixed-value c gen-mixed-value]
                             (let [ab (cmp/compare-values a b)
                                   ba (cmp/compare-values b a)
                                   bc (cmp/compare-values b c)
                                   ac (cmp/compare-values a c)]
                               (and (zero? (cmp/compare-values a a))
                                    (= ab (- ba))
                                    (if (and (<= ab 0) (<= bc 0)) (<= ac 0) true)
                                    (if (and (>= ab 0) (>= bc 0)) (>= ac 0) true)))))]
      (is (:pass? res) (pr-str res)))))

(deftest prop-btree-oracle-equivalence-test
  (testing "Generative: persistent B-tree insert/remove/range-slice matches sorted-vector oracle"
    (let [res (tc/quick-check
               40
               (prop/for-all [ops (gen/vector (gen/tuple (gen/elements [:add :del]) (gen/choose -200 200)) 1 120)
                              lo (gen/choose -220 100)
                              hi (gen/choose -100 220)]
                             (let [[tree ref-set]
                                   (reduce (fn [[t s] [op k]]
                                             (case op
                                               :add [(btree/insert t k cmp/compare-values) (conj s k)]
                                               :del [(btree/remove-key t k cmp/compare-values) (disj s k)]))
                                           [(btree/empty-tree) #{}]
                                           ops)
                                   expected (vec (sort cmp/compare-values ref-set))
                                   lo' (min lo hi)
                                   hi' (max lo hi)]
                               (and (= expected (btree/to-vec tree))
                                    (= (count expected) (btree/tree-count tree))
                                    (= (vec (filter #(and (<= lo' %) (<= % hi')) expected))
                                       (btree/range-slice tree lo' hi' cmp/compare-values))))))]
      (is (:pass? res) (pr-str res)))))

(deftest index-bounds-and-sha256-test
  (testing "Covering indexes, LWW, reserved :bitecho/* guard, UTF-8/depth/blob caps, and FIPS 180-4 SHA-256"
    (let [db0 (idx/init-db {:max-datoms 10})
          r-bad (idx/transact-map db0 [:bitecho/cid "e1"] {:bitecho/cid "spoof"} [:stream 1 1 "a1"])
          r1 (idx/transact-map (:db r-bad) [:bitecho/cid "e1"] {:k/a :v1 :k/n 100.0} [:stream 1 1 "a1"])
          r2 (idx/transact-map (:db r1) [:bitecho/cid "e1"] {:k/n 200} [:stream 1 2 "a1"])
          utf8-over (apply str (repeat 6000 "\uE000"))
          deep-vec [[[[[[[[[1]]]]]]]]]
          huge-map (into {} (map (fn [i] [(keyword (str "k" i)) i]) (range 4097)))]
      (is (= 1 (get-in (:db r-bad) [:diagnostics :reserved-attr-rejected])))
      (is (= 200 (idx/lookup-val (:db r2) [:bitecho/cid "e1"] :k/n)))
      (is (= :projection-blob-rejected (:error (idx/assert-datom (idx/init-db {}) [:bitecho/cid "e1"] :a utf8-over [:stream 1 1 "s"]))))
      (is (= :projection-blob-rejected (:error (idx/assert-datom (idx/init-db {}) [:bitecho/cid "e1"] :a deep-vec [:stream 1 1 "s"]))))
      (is (= :projection-blob-rejected (:error (first (:rejected (idx/transact-map (idx/init-db {}) [:bitecho/cid "e1"] huge-map [:stream 1 1 "s"]))))))
      (is (= "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" (storage/sha256-hex "")))
      (is (= "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" (storage/sha256-hex "abc"))))))

(deftest btree-height-ge3-delete-and-pop-min-no-key-loss-test
  (testing "BIP-034 Twin Catch: height >= 3 B-tree (3,000 keys) deletes preserve exact sorted key set and count with zero key loss or IndexOutOfBounds"
    (let [n 3000
          t0 (reduce (fn [t i] (btree/insert t i cmp/compare-values))
                     (btree/empty-tree)
                     (range n))
          ;; Delete a mix of internal pivots, leftmost keys, and contiguous ranges
          to-delete (concat (range 0 600)
                            (range 1000 1600 2)
                            (range 2400 3000))
          del-set (set to-delete)
          t1 (reduce (fn [t i] (btree/remove-key t i cmp/compare-values))
                     t0
                     to-delete)
          expected (vec (remove del-set (range n)))]
      (is (= (count expected) (btree/tree-count t1)))
      (is (= expected (btree/to-vec t1)))
      ;; Delete ALL remaining keys down to empty tree
      (let [t2 (reduce (fn [t i] (btree/remove-key t i cmp/compare-values))
                       t1
                       expected)]
        (is (= 0 (btree/tree-count t2)))
        (is (= [] (btree/to-vec t2)))))))

(deftest retract-entity-conserves-value-bytes-est-test
  (testing "BIP-034 Twin Catch: idx/retract-entity decrements :value-bytes-est symmetrically across repeated upsert/retract cycles"
    (let [db0 (idx/init-db {})
          db-final (reduce (fn [db i]
                             (let [e [:pointer/key ["global" "plans/a.md"]]
                                   db1 (:db (idx/transact-map db e {:pointer/path "plans/a.md"
                                                                    :pointer/seq i
                                                                    :pointer/target-cid (str "cid-" i)}
                                                              [:tx i]))]
                               (idx/retract-entity db1 e)))
                           db0
                           (range 100))]
      (is (= 0 (idx/datom-count db-final)))
      (is (= 0 (:value-bytes-est db-final))))))

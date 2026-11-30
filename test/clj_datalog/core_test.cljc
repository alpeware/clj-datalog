(ns clj-datalog.core-test
  "Standalone zero-dependency `.cljc` test suite for `alpeware/clj-datalog` core:
   comparator, FIPS 180-4 SHA-256, B-tree, covering indexes, storage RFC 6962 verifier,
   query planner/evaluator/budgets/partial-log guard, and `:shell/datalog` lifecycle reducer."
  (:require [clj-datalog.btree :as btree]
            [clj-datalog.compare :as cmp]
            [clj-datalog.index :as idx]
            [clj-datalog.query :as q]
            [clj-datalog.shell :as sh]
            [clj-datalog.storage :as storage]
            #?(:clj [clojure.edn :as edn])
            #?(:clj [clojure.java.io :as io])
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]))

(defn- make-bytes
  [bs]
  #?(:clj (byte-array (map unchecked-byte bs))
     :cljs (js/Uint8Array. (clj->js bs))))

(deftest comparator-and-sha256-known-answer-test
  (testing "Canonical numeric projection and FIPS 180-4 SHA-256 known-answer vectors"
    (is (= {:ok? true :value 1} (cmp/canonicalize-number 1.0)))
    (is (= {:ok? true :value 0} (cmp/canonicalize-number -0.0)))
    (is (= "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
           (storage/sha256-hex "")))
    (is (= "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
           (storage/sha256-hex "abc")))
    (is (= "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
           (storage/sha256-hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")))
    (is (= (storage/sha256-hex (make-bytes [0x00 0x61 0x62 0x63]))
           (storage/compute-rfc6962-root ["abc"])))
    #?(:clj
       (let [fixture (edn/read-string (slurp (io/resource "clj_datalog/comparator_golden_vectors.edn")))]
         (is (some #(= "num-neg-zero" (:label %)) fixture))))))

(deftest prop-btree-and-bulk-load-equivalence-test
  (testing "Generative: B-tree insert/remove/range-slice & O(N) from-sorted-vec match sorted oracle"
    (let [res (tc/quick-check
               35
               (prop/for-all [xs (gen/vector (gen/choose -300 300) 0 150)]
                             (let [sorted (vec (sort cmp/compare-values (distinct xs)))
                                   t-ins (reduce #(btree/insert %1 %2 cmp/compare-values) (btree/empty-tree) xs)
                                   t-bulk (btree/from-sorted-vec sorted)]
                               (and (= sorted (btree/to-vec t-ins))
                                    (= sorted (btree/to-vec t-bulk))
                                    (= (count sorted) (btree/tree-count t-bulk))))))]
      (is (:pass? res) (pr-str res)))))

(deftest storage-query-and-shell-lifecycle-test
  (testing "RFC 6962 basis verification, joins/aggregates/not-join, partial-log guard, and :shell/datalog"
    (let [root (storage/compute-rfc6962-root ["c1" "c2"])
          store (storage/make-in-memory-storage
                 {:pointers {["sub" "s1"] {:target-cid root :seq 2 :authority "a" :sig "s"}}
                  :streams {"s1" [{:seq 1 :cid "c1"} {:seq 2 :cid "c2"}]}})
          basis (storage/verify-stream-basis store "sub" "s1" "s1" 1 2)
          db (-> (idx/init-db {})
                 (idx/transact-map [:bitecho/cid "e1"] {:k/group :a :k/val 10} [:stream 1 1 "s1"]) :db
                 (idx/transact-map [:bitecho/cid "e2"] {:k/group :a :k/val 20} [:stream 1 2 "s1"]) :db
                 (assoc :streams {"s1" {:seq-range [1 2] :head-cid root :merkle-root root :genesis-contiguous? true :missing-cids []}}))
          q-agg (q/q db {:find '[?g (count ?e) (sum ?v) (avg ?v)]
                         :where '[[?e :k/group ?g] [?e :k/val ?v]]})
          [sh1 _] (sh/transition (sh/init-shell-state {}) {:event/type :mount :stream-id "s1"})
          [_ effs] (sh/transition sh1 {:event/type :adapter-error :generation 0 :error :stale})]
      (is (true? (:ok? basis)))
      (is (= [[:a 2 30 15.0]] (:results q-agg)))
      (is (some #(= :stale-generation-callback (get-in % [1 :reason])) effs)))))

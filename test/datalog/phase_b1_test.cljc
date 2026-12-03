(ns datalog.phase-b1-test
  "Strict-TDD cross-platform (.cljc) tests for HIVE-BIP-002-B Phase B1 (v2 `alpeware/clj-fressian`):
   1. Canonical Fressian + pure `.cljc` LZ4 checkpoint roundtrip + query equivalence
   2. Native `bytes` datom values roundtrip bit-identically (closes B1 L2)
   3. Strict datom 4-tuple & sortedness validation before O(N) bulk-load (closes B1 L1)
   4. Bounded LZ4 decompression cap (closes B1 L5) + post-decrypt AAD cross-check
   5. F1 basis preservation + F5 strict `:checkpoint/version 2` (v1 fails closed to genesis replay)
   6. Generative `test.check` DB encode/restore bit-identical EAVT/AEVT/AVET equivalence."
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [datalog.btree :as btree]
            [datalog.checkpoint :as cp]
            [datalog.compare :as cmp]
            [datalog.index :as idx]
            [datalog.query :as q]
            [fressian.core :as fressian]))

(defn- make-bytes
  [bs]
  #?(:clj (byte-array (map unchecked-byte bs))
     :cljs (js/Uint8Array. (clj->js bs))))

(defn- sample-complete-db
  []
  (let [db0 (idx/init-db {:schema {:node/tag {:db/cardinality :db.cardinality/many}}})
        db1 (-> db0
                (idx/transact-map [:bitecho/cid "e1"]
                                  {:node/name "alpha" :node/score 10 :node/tag :t1 :node/raw (make-bytes [0 127 128 255])}
                                  [:stream 1 1 "s1"]) :db
                (idx/transact-map [:bitecho/cid "e2"]
                                  {:node/name "beta" :node/score 20 :node/tag :t2}
                                  [:stream 1 2 "s1"]) :db
                (assoc :streams {"s1" {:seq-range [1 2]
                                       :head-cid "h-s1"
                                       :merkle-root "m-s1"
                                       :genesis-contiguous? true
                                       :missing-cids []}}))]
    db1))

(deftest checkpoint-v2-fressian-and-guards-test
  (testing "v2 Canonical Fressian + LZ4 roundtrip preserves native bytes (B1 L2), datoms, basis, and queries"
    (let [db (sample-complete-db)
          enc (cp/encode-checkpoint db {:codec :fressian+lz4})
          _ (is (true? (:ok? enc)))
          _ (is (= 2 (get-in enc [:manifest :checkpoint/version])))
          _ (is (= :fressian+lz4 (get-in enc [:manifest :checkpoint/codec])))
          _ (is (= 64 (count (:plaintext-sha256 enc))))
          _ (is (fressian/bytes? (:aad-bytes enc)))
          restored (cp/restore-checkpoint {:payload-bytes (:payload-bytes enc)
                                           :codec :fressian+lz4
                                           :expected-plaintext-sha256 (:plaintext-sha256 enc)
                                           :expected-schema (:schema db)
                                           :expected-aad-map (:aad-map enc)})
          db' (:db restored)
          raw-orig (idx/lookup-val db [:bitecho/cid "e1"] :node/raw)
          raw-rest (idx/lookup-val db' [:bitecho/cid "e1"] :node/raw)]
      (is (true? (:ok? restored)))
      (is (zero? (cmp/compare-values raw-orig raw-rest))
          "B1 L2 CLOSED: native byte-array datom values MUST roundtrip bit-identically")
      (is (= (:streams db) (:streams db')))
      (let [q1 (q/q db {:find '[?name ?s] :where '[[?e :node/name ?name] [?e :node/score ?s]]})
            q2 (q/q db' {:find '[?name ?s] :where '[[?e :node/name ?name] [?e :node/score ?s]]})]
        (is (= (set (:results q1)) (set (:results q2))))
        (is (true? (get-in q2 [:basis :complete-history?]))))))

  (testing "F1 basis preservation: partial checkpoint NEVER promotes to :complete-history? true"
    (let [partial-db (assoc (sample-complete-db)
                            :streams {"s1" {:seq-range [5 10]
                                            :head-cid "h-s1"
                                            :merkle-root "m-s1"
                                            :genesis-contiguous? false
                                            :missing-cids ["c3"]}})
          enc (cp/encode-checkpoint partial-db {:codec :fressian})
          restored (cp/restore-checkpoint {:payload-bytes (:payload-bytes enc)
                                           :codec :fressian
                                           :expected-plaintext-sha256 (:plaintext-sha256 enc)
                                           :expected-schema (:schema partial-db)})
          db' (:db restored)
          q-closed (q/q db' {:find '[(count ?e)] :where '[[?e :node/name _]]})]
      (is (true? (:ok? restored)))
      (is (false? (get-in db' [:streams "s1" :genesis-contiguous?])))
      (is (= ["c3"] (get-in db' [:streams "s1" :missing-cids])))
      (is (= :incomplete-log-for-closed-world-query (:error q-closed)))))

  (testing "F5 v1 rejection + B1 L1 unsorted/corrupt datoms + B1 L5 decompressed cap + AAD mismatch + delta gap"
    (let [db (sample-complete-db)
          enc (cp/encode-checkpoint db {:codec :fressian+lz4})
          ;; F5: v1 checkpoint fails closed to genesis replay
          v1-bytes (fressian/encode-canonical (assoc (:manifest enc) :checkpoint/version 1))
          v1-res (cp/restore-checkpoint {:canonical-bytes v1-bytes
                                         :codec :fressian
                                         :expected-plaintext-sha256 (cp/canonical-sha256 v1-bytes)
                                         :expected-schema (:schema db)})
          ;; F5 + L2: genuine v1 EDN-encoded checkpoint text fails closed to genesis replay
          v1-edn-bytes #?(:clj (.getBytes "{:checkpoint/version 1 :checkpoint/codec :edn :checkpoint/datoms []}" "UTF-8")
                          :cljs (.encode (js/TextEncoder.) "{:checkpoint/version 1 :checkpoint/codec :edn :checkpoint/datoms []}"))
          v1-edn-res (cp/restore-checkpoint {:canonical-bytes v1-edn-bytes
                                             :codec :fressian
                                             :expected-plaintext-sha256 (cp/canonical-sha256 v1-edn-bytes)
                                             :expected-schema (:schema db)})
          ;; B1 L1: unsorted datoms rejected before bulk-load
          unsorted-m (assoc (:manifest enc) :checkpoint/datoms (vec (reverse (:checkpoint/datoms (:manifest enc)))))
          unsorted-bytes (fressian/encode-canonical unsorted-m)
          unsorted-res (cp/restore-checkpoint {:canonical-bytes unsorted-bytes
                                               :codec :fressian
                                               :expected-plaintext-sha256 (cp/canonical-sha256 unsorted-bytes)
                                               :expected-schema (:schema db)})
          ;; B1 L5: decompressed cap enforced
          cap-res (cp/restore-checkpoint {:payload-bytes (:payload-bytes enc)
                                          :codec :fressian+lz4
                                          :expected-plaintext-sha256 (:plaintext-sha256 enc)
                                          :expected-schema (:schema db)
                                          :max-decompressed-bytes 16})
          ;; Post-decrypt AAD cross-check
          aad-res (cp/restore-checkpoint {:payload-bytes (:payload-bytes enc)
                                          :codec :fressian+lz4
                                          :expected-plaintext-sha256 (:plaintext-sha256 enc)
                                          :expected-schema (:schema db)
                                          :expected-aad-map (assoc (:aad-map enc) :schema-hash "foreign")})
          bad-codec (cp/encode-checkpoint db {:codec :edn+gzip})
          gap-res (cp/verify-delta-compatibility db "s1" [{:seq 4 :cid "c4"}])]
      (is (= :unsupported-checkpoint-version (:error v1-res)))
      (is (= :genesis-replay (get-in v1-res [:diagnose :fallback])))
      (is (false? (:ok? v1-edn-res)))
      (is (= :genesis-replay (get-in v1-edn-res [:diagnose :fallback])))
      (is (= :checkpoint-corrupt-datoms (:error unsorted-res)))
      (is (= :genesis-replay (get-in unsorted-res [:diagnose :fallback])))
      (is (= :checkpoint-decompressed-size-exceeded (:error cap-res)))
      (is (= :checkpoint-aad-mismatch (:error aad-res)))
      (is (= :unsupported-checkpoint-codec (:error bad-codec)))
      (is (= :checkpoint-basis-mismatch (:error gap-res))))))

(deftest prop-checkpoint-roundtrip-equivalence-test
  (testing "Generative: random DBs roundtrip through v2 Fressian+LZ4 checkpoint with bit-identical indexes"
    (let [res (tc/quick-check
               30
               (prop/for-all [rows (gen/vector
                                    (gen/tuple (gen/choose 1 15)
                                               (gen/elements [:k1 :k2 :k3])
                                               (gen/choose -100 100))
                                    1 25)]
                             (let [db0 (reduce (fn [d [i [id k v]]]
                                                 (:db (idx/assert-datom d [:bitecho/cid (str "e" id)] k v [:stream 1 (inc i) "s"])))
                                               (idx/init-db {})
                                               (map-indexed vector rows))
                                   db (assoc db0 :streams {"s" {:seq-range [1 (count rows)]
                                                                :head-cid "h"
                                                                :merkle-root "m"
                                                                :genesis-contiguous? true
                                                                :missing-cids []}})
                                   enc (cp/encode-checkpoint db {:codec :fressian+lz4})
                                   rst (cp/restore-checkpoint {:payload-bytes (:payload-bytes enc)
                                                               :codec :fressian+lz4
                                                               :expected-plaintext-sha256 (:plaintext-sha256 enc)
                                                               :expected-schema (:schema db)
                                                               :expected-aad-map (:aad-map enc)})
                                   db' (:db rst)]
                               (and (true? (:ok? enc))
                                    (true? (:ok? rst))
                                    (= (btree/to-vec (:eavt db)) (btree/to-vec (:eavt db')))
                                    (= (btree/to-vec (:aevt db)) (btree/to-vec (:aevt db')))
                                    (= (btree/to-vec (:avet db)) (btree/to-vec (:avet db')))
                                    (= (:streams db) (:streams db'))))))]
      (is (:pass? res) (pr-str res)))))

(deftest prop-build-aad-map-heterogeneous-stream-ids-test
  (testing "Generative (BIP-034 Phase 0): build-aad-map sorts heterogeneous stream IDs via total-order compare-values without ClassCastException/CompareError"
    (let [stream-id-gen (gen/one-of [gen/string-alphanumeric
                                     gen/keyword
                                     gen/small-integer
                                     (gen/tuple gen/string-alphanumeric gen/string-alphanumeric)])
          res (tc/quick-check
               50
               (prop/for-all [ids (gen/vector-distinct stream-id-gen {:min-elements 2 :max-elements 8})]
                             (let [streams (into {}
                                                 (map-indexed
                                                  (fn [i sid]
                                                    [sid {:seq-range [1 (inc i)]
                                                          :merkle-root (str "m-" i)}])
                                                  ids))
                                   aad (cp/build-aad-map {:checkpoint/version cp/CHECKPOINT-VERSION
                                                          :checkpoint/codec :fressian+lz4
                                                          :checkpoint/schema-hash "abc"
                                                          :checkpoint/streams streams})
                                   expected-ids (vec (sort cmp/compare-values ids))]
                               (and (= expected-ids (:stream-ids aad))
                                    (= (mapv #(get-in streams [% :seq-range]) expected-ids)
                                       (:seq-ranges aad))
                                    (= (mapv #(get-in streams [% :merkle-root]) expected-ids)
                                       (:merkle-roots aad))))))]
      (is (:pass? res) (pr-str res)))))

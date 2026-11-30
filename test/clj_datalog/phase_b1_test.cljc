(ns clj-datalog.phase-b1-test
  "Strict-TDD cross-platform (.cljc) tests for HIVE-BIP-002-B Phase B1:
   1. Canonical checkpoint encode/restore roundtrip + query equivalence
   2. F1 basis preservation: partial checkpoints NEVER promote to :complete-history? true
   3. F5 strict :checkpoint/version bump + :codec restriction (#{:edn :edn+gzip}) + schema-hash guard
   4. Plaintext SHA-256 re-hash verification + delta-replay gap fail-closed (:checkpoint-basis-mismatch)
   5. Generative `test.check` DB encode/restore bit-identical EAVT/AEVT/AVET equivalence."
  (:require [clj-datalog.btree :as btree]
            [clj-datalog.checkpoint :as cp]
            [clj-datalog.index :as idx]
            [clj-datalog.query :as q]
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]))

(defn- sample-complete-db
  []
  (let [db0 (idx/init-db {:schema {:node/tag {:db/cardinality :db.cardinality/many}}})
        db1 (-> db0
                (idx/transact-map [:bitecho/cid "e1"] {:node/name "alpha" :node/score 10 :node/tag :t1} [:stream 1 1 "s1"]) :db
                (idx/transact-map [:bitecho/cid "e2"] {:node/name "beta" :node/score 20 :node/tag :t2} [:stream 1 2 "s1"]) :db
                (assoc :streams {"s1" {:seq-range [1 2]
                                       :head-cid "h-s1"
                                       :merkle-root "m-s1"
                                       :genesis-contiguous? true
                                       :missing-cids []}}))]
    db1))

(deftest checkpoint-encode-restore-and-f1-f5-guards-test
  (testing "HIVE-BIP-002-B §2.2: canonical EDN checkpoint roundtrip preserves datoms, basis, and query results"
    (let [db (sample-complete-db)
          enc (cp/encode-checkpoint db {:codec :edn+gzip})
          _ (is (true? (:ok? enc)))
          _ (is (= 1 (get-in enc [:manifest :checkpoint/version])))
          _ (is (= :edn+gzip (get-in enc [:manifest :checkpoint/codec])))
          _ (is (= 64 (count (:plaintext-sha256 enc))))
          _ (is (contains? (:aad-map enc) :schema-hash))
          _ (is (contains? (:aad-map enc) :codec))
          restored (cp/restore-checkpoint {:canonical-edn (:canonical-edn enc)
                                           :expected-plaintext-sha256 (:plaintext-sha256 enc)
                                           :expected-schema (:schema db)})
          db' (:db restored)]
      (is (true? (:ok? restored)))
      (is (= (btree/to-vec (:eavt db)) (btree/to-vec (:eavt db'))))
      (is (= (btree/to-vec (:aevt db)) (btree/to-vec (:aevt db'))))
      (is (= (btree/to-vec (:avet db)) (btree/to-vec (:avet db'))))
      (is (= (:streams db) (:streams db')))
      (let [q1 (q/q db {:find '[?name ?s] :where '[[?e :node/name ?name] [?e :node/score ?s]]})
            q2 (q/q db' {:find '[?name ?s] :where '[[?e :node/name ?name] [?e :node/score ?s]]})]
        (is (= (set (:results q1)) (set (:results q2))))
        (is (true? (get-in q2 [:basis :complete-history?]))))))

  (testing "F1 basis preservation: partial checkpoint NEVER promotes to :complete-history? true on restore"
    (let [partial-db (assoc (sample-complete-db)
                            :streams {"s1" {:seq-range [5 10]
                                            :head-cid "h-s1"
                                            :merkle-root "m-s1"
                                            :genesis-contiguous? false
                                            :missing-cids ["c3"]}})
          enc (cp/encode-checkpoint partial-db {:codec :edn})
          restored (cp/restore-checkpoint {:canonical-edn (:canonical-edn enc)
                                           :expected-plaintext-sha256 (:plaintext-sha256 enc)
                                           :expected-schema (:schema partial-db)})
          db' (:db restored)
          q-closed (q/q db' {:find '[(count ?e)] :where '[[?e :node/name _]]})]
      (is (true? (:ok? restored)))
      (is (false? (get-in db' [:streams "s1" :genesis-contiguous?])))
      (is (= ["c3"] (get-in db' [:streams "s1" :missing-cids])))
      (is (false? (:ok? q-closed)))
      (is (= :incomplete-log-for-closed-world-query (:error q-closed)))))

  (testing "F5 & Twin Catch #2: version mismatch, unsupported codec, schema mismatch, tampered plaintext, and delta gap all fail closed with :diagnose"
    (let [db (sample-complete-db)
          enc (cp/encode-checkpoint db {:codec :edn})
          bad-codec (cp/encode-checkpoint db {:codec :fressian})
          bad-hash (cp/restore-checkpoint {:canonical-edn (:canonical-edn enc)
                                           :expected-plaintext-sha256 "0000000000000000000000000000000000000000000000000000000000000000"
                                           :expected-schema (:schema db)})
          bad-schema (cp/restore-checkpoint {:canonical-edn (:canonical-edn enc)
                                             :expected-plaintext-sha256 (:plaintext-sha256 enc)
                                             :expected-schema {:other/attr {:db/cardinality :db.cardinality/many}}})
          v99-edn (pr-str (assoc (:manifest enc) :checkpoint/version 99))
          v99-res (cp/restore-checkpoint {:canonical-edn v99-edn
                                          :expected-plaintext-sha256 (cp/canonical-sha256 v99-edn)
                                          :expected-schema (:schema db)})
          ;; Delta gap check: checkpoint ends at seq 2, delta starts at seq 4 (missing seq 3) -> :checkpoint-basis-mismatch
          gap-res (cp/verify-delta-compatibility db "s1" [{:seq 4 :cid "c4"} {:seq 5 :cid "c5"}])]
      (is (false? (:ok? bad-codec)))
      (is (= :unsupported-checkpoint-codec (:error bad-codec)))
      (is (false? (:ok? bad-hash)))
      (is (= :checkpoint-plaintext-hash-mismatch (:error bad-hash)))
      (is (= :genesis-replay (get-in bad-hash [:diagnose :fallback])))
      (is (false? (:ok? bad-schema)))
      (is (= :checkpoint-schema-mismatch (:error bad-schema)))
      (is (= :genesis-replay (get-in bad-schema [:diagnose :fallback])))
      (is (false? (:ok? v99-res)))
      (is (= :unsupported-checkpoint-version (:error v99-res)))
      (is (= :genesis-replay (get-in v99-res [:diagnose :fallback])))
      (is (false? (:ok? gap-res)))
      (is (= :checkpoint-basis-mismatch (:error gap-res)))
      (is (= :genesis-replay (get-in gap-res [:diagnose :fallback]))))))

(deftest prop-checkpoint-roundtrip-equivalence-test
  (testing "Generative: random DBs roundtrip through checkpoint encode/restore with bit-identical indexes"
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
                                   enc (cp/encode-checkpoint db {:codec :edn})
                                   rst (cp/restore-checkpoint {:canonical-edn (:canonical-edn enc)
                                                               :expected-plaintext-sha256 (:plaintext-sha256 enc)
                                                               :expected-schema (:schema db)})
                                   db' (:db rst)]
                               (and (true? (:ok? enc))
                                    (true? (:ok? rst))
                                    (= (btree/to-vec (:eavt db)) (btree/to-vec (:eavt db')))
                                    (= (btree/to-vec (:aevt db)) (btree/to-vec (:aevt db')))
                                    (= (btree/to-vec (:avet db)) (btree/to-vec (:avet db')))
                                    (= (:streams db) (:streams db'))))))]
      (is (:pass? res) (pr-str res)))))

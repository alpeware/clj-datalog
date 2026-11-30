(ns clj-datalog.phase-a1-test
  "Strict-TDD cross-platform (.cljc) tests for Phase A1 core invariants (ported to standalone `alpeware/clj-datalog`, B3 L1):
   1. ILogStorage + RFC 6962 genesis-contiguous basis verification
   2. Query engine: joins, :in, predicates, aggregates, not/not-join, pull, single-stream as-of/since
   3. Hard budgets (:max-steps, :max-datoms-scanned, :timeout-ms) & fail-closed partial-log guard
   4. Generative `test.check` join oracle & `:shell/datalog` stale-generation lifecycle."
  (:require [clj-datalog.index :as idx]
            [clj-datalog.query :as q]
            [clj-datalog.shell :as sh]
            [clj-datalog.storage :as storage]
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]))

(defn- sample-db
  []
  (-> (idx/init-db {})
      (idx/transact-map [:bitecho/cid "ep-1"] {:entity/type :ep :ep/id "ep-1" :ep/reward 1.0} [:stream 1 1 "ep-1"]) :db
      (idx/transact-map [:bitecho/cid "t1"] {:entity/type :turn :turn/ep [:bitecho/cid "ep-1"] :turn/actor :axiom :turn/ms 100} [:stream 1 1 "ep-1"]) :db
      (idx/transact-map [:bitecho/cid "t2"] {:entity/type :turn :turn/ep [:bitecho/cid "ep-1"] :turn/actor :simon :turn/ms 200} [:stream 1 2 "ep-1"]) :db
      (idx/transact-map [:bitecho/cid "ep-2"] {:entity/type :ep :ep/id "ep-2" :ep/reward 0.25} [:stream 1 1 "ep-2"]) :db
      (idx/transact-map [:bitecho/cid "t3"] {:entity/type :turn :turn/ep [:bitecho/cid "ep-2"] :turn/actor :lumen :turn/ms 400} [:stream 1 1 "ep-2"]) :db
      (assoc :streams {"ep-1" {:seq-range [1 2] :head-cid "h1" :genesis-contiguous? true :merkle-root "m1" :missing-cids []}
                       "ep-2" {:seq-range [1 1] :head-cid "h2" :genesis-contiguous? true :merkle-root "m2" :missing-cids []}})))

(deftest storage-basis-and-query-features-test
  (testing "RFC 6962 basis verification, joins, aggregates, not-join, pull, and single-stream as-of"
    (let [root (storage/compute-rfc6962-root ["c1" "c2"])
          store (storage/make-in-memory-storage
                 {:pointers {["sub" "s1"] {:target-cid root :seq 2 :authority "a1" :sig "s1"}}
                  :streams {"s1" [{:seq 1 :cid "c1"} {:seq 2 :cid "c2"}]}})
          bad-store (storage/make-in-memory-storage
                     {:pointers {["sub" "s1"] {:target-cid "deadbeef" :seq 2 :authority "a1" :sig "s1"}}
                      :streams {"s1" [{:seq 1 :cid "c1"} {:seq 2 :cid "c2"}]}})
          db (sample-db)
          agg (q/q db {:find '[(count ?t) (min ?ms) (max ?ms) (sum ?ms) (avg ?ms)]
                       :where '[[?t :turn/ms ?ms]]})
          nj (q/q db {:find '[?ep-id]
                      :where '[[?e :ep/id ?ep-id]
                               (not-join [?e]
                                         [?t :turn/ep ?e]
                                         [?t :turn/actor :lumen])]})
          pulled (q/pull db [:turn/actor :turn/ms] [:bitecho/cid "t2"])
          single-db (assoc db :streams {"ep-1" {:seq-range [1 2] :head-cid "h1" :genesis-contiguous? true :merkle-root "m1" :missing-cids []}})
          as-of-db (q/as-of single-db "ep-1" [:stream 1 1 "ep-1"])]
      (is (true? (:ok? (storage/verify-stream-basis store "sub" "s1" "s1" 1 2))))
      (is (= :basis-verification-failed (:error (storage/verify-stream-basis bad-store "sub" "s1" "s1" 1 2))))
      (is (= [[3 100 400 700 (/ 700.0 3.0)]] (:results agg)))
      (is (= [["ep-1"]] (:results nj)))
      (is (= {:turn/actor :simon :turn/ms 200} pulled))
      (is (= :cross-stream-as-of-requires-single-stream (:error (q/as-of db "ep-1" [:stream 1 1 "ep-1"]))))
      (is (true? (:ok? (q/q as-of-db {:find '[?a] :where '[[?t :turn/actor ?a]]})))))))

(deftest partial-log-budgets-and-guards-test
  (testing "Partial-log closed-world guard, budgets, unbound full-scan guard, and malformed not-join"
    (let [db (sample-db)
          partial-db (assoc db :streams {"ep-1" {:seq-range [2 2] :head-cid "h1" :genesis-contiguous? false :merkle-root "m1" :missing-cids []}})
          tick (atom 0)]
      (is (= :incomplete-log-for-closed-world-query (:error (q/q partial-db {:find '[(count ?t)] :where '[[?t :turn/ms _]]}))))
      (is (true? (:partial-result? (q/q partial-db {:find '[(count ?t)] :where '[[?t :turn/ms _]]} {:allow-partial? true}))))
      (is (= :query-budget-exceeded (:error (q/q db {:find '[?t] :where '[[?t :turn/ms _]]} {:max-steps 1}))))
      (is (= :query-budget-exceeded (:error (q/q db {:find '[?t] :where '[[?t :turn/ms _]]} {:timeout-ms 50 :now-ms-fn #(swap! tick + 100)}))))
      (is (= :unbound-full-scan-rejected (:error (q/q db {:find '[?e ?a ?v] :where '[[?e ?a ?v]]}))))
      (is (thrown-with-msg? #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo)
                            #"Invalid \(not-join"
                            (q/parse-query {:find '[?e] :where '[[?e :a ?v] (not-join)]}))))))

(deftest prop-join-oracle-and-shell-lifecycle-test
  (testing "Generative: join oracle equivalence and generation-tagged :shell/datalog reducer"
    (let [j-res (tc/quick-check
                 30
                 (prop/for-all [rows (gen/vector (gen/tuple (gen/choose 1 10) (gen/elements [:red :blue]) (gen/choose 1 5)) 1 20)]
                               (let [db (reduce (fn [d [id c s]]
                                                  (:db (idx/transact-map d [:bitecho/cid (str "n" id)] {:c c :s s} [:stream 1 id "s"])))
                                                (idx/init-db {}) rows)
                                     qr (q/q db {:find '[?e ?s] :where '[[?e :c :red] [?e :s ?s] [(>= ?s 3)]]})
                                     final-m (reduce (fn [m [id c s]] (assoc m [:bitecho/cid (str "n" id)] {:c c :s s})) {} rows)
                                     expected (set (for [[e {:keys [c s]}] final-m :when (and (= c :red) (>= s 3))] [e s]))]
                                 (and (true? (:ok? qr)) (= expected (set (:results qr)))))))
          s-res (tc/quick-check
                 30
                 (prop/for-all [cmds (gen/vector
                                      (gen/one-of [(gen/return {:event/type :mount :stream-id "s1"})
                                                   (gen/return {:event/type :reset})
                                                   (gen/fmap #(hash-map :event/type :adapter-error :generation % :error :io) (gen/choose 0 5))])
                                      1 25)]
                               (let [{:keys [ok?]}
                                     (reduce (fn [{:keys [st ok?]} ev]
                                               (let [cur (:generation st)
                                                     [st' effs] (sh/transition st ev)
                                                     stale? (and (contains? ev :generation) (< (:generation ev) cur))
                                                     diag? (some #(= :stale-generation-callback (get-in % [1 :reason])) effs)]
                                                 {:st st' :ok? (if stale? (and ok? (boolean diag?)) ok?)}))
                                             {:st (sh/init-shell-state {}) :ok? true}
                                             cmds)]
                                 ok?)))]
      (is (:pass? j-res) (pr-str j-res))
      (is (:pass? s-res) (pr-str s-res)))))

(ns clj-datalog.phase-b0-test
  "Strict-TDD cross-platform (.cljc) tests for HIVE-BIP-002-B Phase B0:
   1. Stratified recursive rules & fail-closed unstratifiable cycle rejection
   2. Generative `test.check` semi-naive transitive closure vs BFS/DFS graph oracle (cyclic & acyclic)
   3. Mutually recursive rules + stratified negation (Rolodex transitive trust with revocation)
   4. Hard deterministic budgets (:max-fixpoint-iterations 1024, :max-derived-tuples) & F2 :partial-result? loudness
   5. 167-turn linear ancestry stop-rule test + Axiom seq 833 LOW (recursive nested not/not-join validation)."
  (:require [clj-datalog.index :as idx]
            [clj-datalog.query :as q]
            [clj-datalog.rules :as rules]
            [clojure.test :refer [deftest is testing]]
            [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]))

(defn- build-graph-db
  [edges]
  (let [db0 (reduce (fn [d [i [u v]]]
                      (:db (idx/transact-map d [:bitecho/cid (str "e" i)]
                                             {:edge/from u :edge/to v}
                                             [:stream 1 (inc i) "g"])))
                    (idx/init-db {:schema {:node/to {:db/cardinality :db.cardinality/many}}})
                    (map-indexed vector edges))
        db1 (reduce (fn [d [i [u v]]]
                      (:db (idx/assert-datom d [:bitecho/cid (str "n" u)] :node/to [:bitecho/cid (str "n" v)]
                                             [:stream 1 (+ 1000 i) "g"])))
                    db0
                    (map-indexed vector edges))]
    (assoc db1 :streams {"g" {:seq-range [1 (max 1 (count edges))]
                              :head-cid "h-g"
                              :genesis-contiguous? true
                              :merkle-root "m-g"
                              :missing-cids []}})))

(defn- bfs-transitive-closure
  "Pure BFS oracle returning set of `[u v]` reachable pairs over directed edge list."
  [edges]
  (let [adj (reduce (fn [m [u v]] (update m u (fnil conj #{}) v)) {} edges)
        nodes (set (mapcat identity edges))]
    (set
     (for [src nodes
           dst (loop [queue (vec (get adj src))
                      visited (set (get adj src))]
                 (if (empty? queue)
                   visited
                   (let [cur (first queue)
                         nxt (remove visited (get adj cur))]
                     (recur (into (subvec queue 1) nxt)
                            (into visited nxt)))))]
       [[:bitecho/cid (str "n" src)] [:bitecho/cid (str "n" dst)]]))))

(deftest stratification-and-validation-test
  (testing "HIVE-BIP-002-B §2.1: unstratifiable negative recursion cycles fail closed"
    (let [db (build-graph-db [[1 2] [2 3]])
          self-neg-rules '[[(bad ?x) [?x :node/to _] (not (bad ?x))]]
          mutual-neg-rules '[[(p ?x) [?x :node/to _] (not (q ?x))]
                             [(q ?x) [?x :node/to _] (not (p ?x))]]
          arity-bad-rules '[[(r ?a) [?a :node/to _]]
                            [(r ?a ?b) [?a :node/to ?b]]]
          r-self (q/q db {:find '[?x] :in '[$ %] :where '[(bad ?x)]} {:inputs [self-neg-rules]})
          r-mutual (q/q db {:find '[?x] :in '[$ %] :where '[(p ?x)]} {:inputs [mutual-neg-rules]})
          r-arity (q/q db {:find '[?x] :in '[$ %] :where '[(r ?x)]} {:inputs [arity-bad-rules]})]
      (is (false? (:ok? r-self)))
      (is (= :unstratifiable-rule-cycle (:error r-self)))
      (is (false? (:ok? r-mutual)))
      (is (= :unstratifiable-rule-cycle (:error r-mutual)))
      (is (false? (:ok? r-arity)))
      (is (= :invalid-rule (:error r-arity)))))

  (testing "Axiom seq 833 LOW: parse-query recursively validates nested not / not-join clauses"
    (is (thrown-with-msg? #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo)
                          #"Invalid \(not-join"
                          (q/parse-query {:find '[?e]
                                          :where '[[?e :a ?v]
                                                   (not (not-join))]})))
    (is (thrown-with-msg? #?(:clj clojure.lang.ExceptionInfo :cljs ExceptionInfo)
                          #"Invalid \(not"
                          (q/parse-query {:find '[?e]
                                          :where '[[?e :a ?v]
                                                   (not-join [?e] (not))]})))))

(deftest prop-recursive-rules-graph-oracle-test
  (testing "Generative: semi-naive transitive closure matches BFS oracle on random cyclic & acyclic graphs"
    (let [reach-rules '[[(reach ?a ?b) [?a :node/to ?b]]
                        [(reach ?a ?b) [?a :node/to ?mid] (reach ?mid ?b)]]
          res (tc/quick-check
               35
               (prop/for-all [edges (gen/vector
                                     (gen/tuple (gen/choose 1 8) (gen/choose 1 8))
                                     1 14)]
                             (let [db (build-graph-db edges)
                                   q-res (q/q db {:find '[?a ?b]
                                                  :in '[$ %]
                                                  :where '[(reach ?a ?b)]}
                                              {:inputs [reach-rules]})
                                   expected (bfs-transitive-closure edges)]
                               (and (true? (:ok? q-res))
                                    (= expected (set (:results q-res)))))))]
      (is (:pass? res) (pr-str res)))))

(deftest mutual-recursion-and-rolodex-trust-test
  (testing "Mutually recursive rules (even/odd hop) and stratified negation (Rolodex trust excluding revoked peers)"
    (let [db0 (idx/init-db {:schema {:rolodex/trusts {:db/cardinality :db.cardinality/many}}})
          db1 (-> db0
                  (idx/assert-datom [:bitecho/cid "alice"] :rolodex/trusts [:bitecho/cid "bob"] [:stream 1 1 "r"]) :db
                  (idx/assert-datom [:bitecho/cid "bob"] :rolodex/trusts [:bitecho/cid "carol"] [:stream 1 2 "r"]) :db
                  (idx/assert-datom [:bitecho/cid "carol"] :rolodex/trusts [:bitecho/cid "dave"] [:stream 1 3 "r"]) :db
                  (idx/assert-datom [:bitecho/cid "alice"] :rolodex/trusts [:bitecho/cid "mallory"] [:stream 1 4 "r"]) :db
                  (idx/assert-datom [:bitecho/cid "mallory"] :rolodex/trusts [:bitecho/cid "eve"] [:stream 1 5 "r"]) :db
                  (idx/assert-datom [:bitecho/cid "mallory"] :rolodex/revoked? true [:stream 1 6 "r"]) :db
                  (assoc :streams {"r" {:seq-range [1 6] :head-cid "h-r" :genesis-contiguous? true :merkle-root "m-r" :missing-cids []}}))
          trust-rules '[[(active-trust ?a ?b)
                         [?a :rolodex/trusts ?b]
                         (not [?a :rolodex/revoked? true])
                         (not [?b :rolodex/revoked? true])]
                        [(trusted ?a ?b)
                         (active-trust ?a ?b)]
                        [(trusted ?a ?b)
                         (active-trust ?a ?mid)
                         (trusted ?mid ?b)]]
          res-trust (q/q db1 {:find '[?target]
                              :in '[$ % ?src]
                              :where '[(trusted ?src ?target)]}
                         {:inputs [trust-rules [:bitecho/cid "alice"]]})
          hop-rules '[[(odd-hop ?a ?b) [?a :rolodex/trusts ?b]]
                      [(odd-hop ?a ?b) [?a :rolodex/trusts ?m] (even-hop ?m ?b)]
                      [(even-hop ?a ?b) [?a :rolodex/trusts ?m] (odd-hop ?m ?b)]]
          res-even (q/q db1 {:find '[?target]
                             :in '[$ % ?src]
                             :where '[(even-hop ?src ?target)]}
                        {:inputs [hop-rules [:bitecho/cid "alice"]]})]
      (is (true? (:ok? res-trust)))
      (is (= #{[[:bitecho/cid "bob"]]
               [[:bitecho/cid "carol"]]
               [[:bitecho/cid "dave"]]}
             (set (:results res-trust)))
          "Revoked mallory and downstream eve MUST be excluded from transitive trust")
      (is (true? (:ok? res-even)))
      (is (= #{[[:bitecho/cid "carol"]]
               [[:bitecho/cid "eve"]]}
             (set (:results res-even)))
          "Mutual recursion even-hop MUST derive exact 2-hop peers"))))

(deftest b0-budgets-and-partial-loudness-test
  (testing "HIVE-BIP-002-B §2.1 & F2: hard fixpoint/tuple budgets and mandatory :partial-result? loudness"
    (let [chain-edges (mapv (fn [i] [i (inc i)]) (range 1 15))
          db (build-graph-db chain-edges)
          reach-rules '[[(reach ?a ?b) [?a :node/to ?b]]
                        [(reach ?a ?b) [?a :node/to ?mid] (reach ?mid ?b)]]
          r-iter (q/q db {:find '[?a ?b] :in '[$ %] :where '[(reach ?a ?b)]}
                      {:inputs [reach-rules] :max-fixpoint-iterations 3})
          r-tuples (q/q db {:find '[?a ?b] :in '[$ %] :where '[(reach ?a ?b)]}
                        {:inputs [reach-rules] :max-derived-tuples 10})
          partial-db (assoc db :streams {"g" {:seq-range [2 14] :head-cid "h-g" :genesis-contiguous? false :merkle-root "m-g" :missing-cids []}})
          neg-rules '[[(safe-edge ?a ?b) [?a :node/to ?b] (not [?b :node/revoked? true])]
                      [(safe-reach ?a ?b) (safe-edge ?a ?b)]
                      [(safe-reach ?a ?b) (safe-edge ?a ?m) (safe-reach ?m ?b)]]
          r-partial-rej (q/q partial-db {:find '[?a ?b] :in '[$ %] :where '[(safe-reach ?a ?b)]}
                             {:inputs [neg-rules]})
          r-partial-ok (q/q partial-db {:find '[?a ?b] :in '[$ %] :where '[(safe-reach ?a ?b)]}
                            {:inputs [neg-rules] :allow-partial? true})]
      (is (= 1024 rules/DEFAULT-MAX-FIXPOINT-ITERATIONS)
          "Twin catch #1: default :max-fixpoint-iterations MUST be 1024 to cover 167-turn ancestry")
      (is (false? (:ok? r-iter)))
      (is (= :query-budget-exceeded (:error r-iter)))
      (is (= :max-fixpoint-iterations (:budget r-iter)))
      (is (false? (:ok? r-tuples)))
      (is (= :query-budget-exceeded (:error r-tuples)))
      (is (= :max-derived-tuples (:budget r-tuples)))
      (is (false? (:ok? r-partial-rej)))
      (is (= :incomplete-log-for-closed-world-query (:error r-partial-rej)))
      (is (true? (:ok? r-partial-ok)))
      (is (true? (:partial-result? r-partial-ok))
          "F2 loudness rule: partial recursive derivation MUST stamp :partial-result? true"))))

(deftest b0-167-turn-ancestry-stop-rule-test
  (testing "Twin catch #1 & #3: 167-turn linear ancestry succeeds under default 1024 budget"
    (let [db0 (reduce (fn [d i]
                        (:db (idx/assert-datom d [:bitecho/cid (str "t" i)] :turn/next [:bitecho/cid (str "t" (inc i))]
                                               [:stream 1 i "ep167"])))
                      (idx/init-db {})
                      (range 1 167))
          db (assoc db0 :streams {"ep167" {:seq-range [1 167] :head-cid "h167" :genesis-contiguous? true :merkle-root "m167" :missing-cids []}})
          anc-rules '[[(anc-from ?cur) [[:bitecho/cid "t1"] :turn/next ?cur]]
                      [(anc-from ?next) (anc-from ?cur) [?cur :turn/next ?next]]]
          res (q/q db {:find '[?desc] :in '[$ %] :where '[(anc-from ?desc)]}
                   {:inputs [anc-rules]})]
      (is (true? (:ok? res)))
      (is (= 166 (count (:results res)))
          "167-turn chain MUST derive all 166 descendants without hitting fixpoint cap"))))

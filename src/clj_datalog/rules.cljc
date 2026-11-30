(ns clj-datalog.rules
  "Pure Sans-IO `.cljc` Stratified Recursive Rules & Semi-Naive Fixpoint Engine
   (`HIVE-BIP-002-B` §2.1).

   - Fail-closed rule parsing & arity consistency checks (`:invalid-rule`)
   - Tarjan SCC stratification guard rejecting any negative recursion cycle
     (`:unstratifiable-rule-cycle`)
   - Semi-naive delta fixpoint evaluation with first-column hash indexing
   - Hard deterministic budgets (`:max-fixpoint-iterations 1024`,
     `:max-derived-tuples 50000`) plus shared query step/scan/timeout budgets."
  (:require [clojure.string :as str]))

(def ^:const DEFAULT-MAX-FIXPOINT-ITERATIONS
  "Default semi-naive fixpoint iteration cap (1024 covers 167-turn linear ancestry L+1=168)."
  1024)

(def ^:const DEFAULT-MAX-DERIVED-TUPLES
  "Default total derived tuple cap across all rule strata."
  50000)

(defn- lvar?
  [x]
  (and (symbol? x) (str/starts-with? (name x) "?")))

(defn- not-clause?
  [c]
  (and (seq? c) (contains? #{'not 'not-join} (first c))))

(defn- rule-call-clause?
  [c]
  (and (seq? c)
       (symbol? (first c))
       (not (contains? #{'not 'not-join} (first c)))))

(defn- validate-body-clause!
  [c]
  (when (seq? c)
    (let [op (first c)]
      (cond
        (= op 'not)
        (do
          (when (< (count c) 2)
            (throw (ex-info "Invalid (not ...) clause in rule body"
                            {:error :invalid-not-clause :clause c})))
          (doseq [sc (rest c)] (validate-body-clause! sc)))

        (= op 'not-join)
        (let [jvars (second c)]
          (when (or (< (count c) 3)
                    (not (vector? jvars))
                    (empty? jvars)
                    (not (every? lvar? jvars)))
            (throw (ex-info "Invalid (not-join [?v ...] clause+) syntax in rule body"
                            {:error :invalid-not-join :clause c})))
          (doseq [sc (drop 2 c)] (validate-body-clause! sc)))))))

(defn parse-rules
  "Parses and validates a Datomic-style rule vector into `{:by-name {sym {:arity n :branches [...]}}}`.
   Fails closed with `:invalid-rule` on malformed heads, non-lvar head params, empty bodies, or arity mismatch."
  [rule-specs]
  (when-not (sequential? rule-specs)
    (throw (ex-info "Rules must be a sequential collection of rule definitions"
                    {:error :invalid-rule :rules rule-specs})))
  (let [by-name
        (reduce
         (fn [acc r]
           (when-not (and (sequential? r) (>= (count r) 2))
             (throw (ex-info "Invalid rule: expected [(head ?a ...) body-clause+]"
                             {:error :invalid-rule :rule r})))
           (let [head (first r)
                 body (vec (rest r))]
             (when-not (and (seq? head)
                            (>= (count head) 2)
                            (symbol? (first head))
                            (not (contains? #{'not 'not-join} (first head)))
                            (every? lvar? (rest head)))
               (throw (ex-info "Invalid rule head: expected (rule-name ?v1 ...)"
                               {:error :invalid-rule :head head})))
             (doseq [bc body]
               (validate-body-clause! bc))
             (let [rname (first head)
                   params (vec (rest head))
                   arity (count params)
                   prev (get acc rname)]
               (when (and prev (not= arity (:arity prev)))
                 (throw (ex-info (str "Rule arity mismatch for " rname)
                                 {:error :invalid-rule :rule rname :expected-arity (:arity prev) :actual-arity arity})))
               (update acc rname
                       (fn [entry]
                         {:arity arity
                          :branches (conj (or (:branches entry) [])
                                          {:name rname :params params :body body})})))))
         {}
         rule-specs)]
    {:by-name by-name}))

(defn- collect-clause-deps
  "Returns seq of `{:dep rule-sym :neg? bool}` referenced by a body clause."
  [c neg? defined-names]
  (cond
    (not-clause? c)
    (let [sub (if (= 'not-join (first c)) (drop 2 c) (rest c))]
      (mapcat #(collect-clause-deps % true defined-names) sub))

    (rule-call-clause? c)
    (let [op (first c)]
      (when (contains? defined-names op)
        [{:dep op :neg? neg?}]))

    :else nil))

(defn rules-have-negation?
  "Returns true if any rule branch (recursively) contains a `not` or `not-join` clause."
  [parsed-rules]
  (letfn [(has-neg? [c]
            (cond
              (not-clause? c) true
              (seq? c) (boolean (some has-neg? (rest c)))
              :else false))]
    (boolean
     (some (fn [{:keys [branches]}]
             (some (fn [{:keys [body]}]
                     (some has-neg? body))
                   branches))
           (vals (:by-name parsed-rules))))))

(defn- tarjan-sccs
  "Pure Tarjan's strongly connected components algorithm.
   Returns SCCs in reverse topological order (dependencies before dependents)."
  [nodes adj]
  (let [state (atom {:idx 0 :indices {} :lowlink {} :stack [] :on-stack #{} :sccs []})]
    (letfn [(strongconnect [v]
              (let [v-idx (:idx @state)]
                (swap! state (fn [s]
                               (-> s
                                   (update :idx inc)
                                   (assoc-in [:indices v] v-idx)
                                   (assoc-in [:lowlink v] v-idx)
                                   (update :stack conj v)
                                   (update :on-stack conj v))))
                (doseq [w (get adj v)]
                  (let [s @state]
                    (cond
                      (not (contains? (:indices s) w))
                      (do
                        (strongconnect w)
                        (swap! state update-in [:lowlink v] min (get-in @state [:lowlink w])))

                      (contains? (:on-stack s) w)
                      (swap! state update-in [:lowlink v] min (get-in @state [:indices w])))))
                (when (= (get-in @state [:lowlink v]) (get-in @state [:indices v]))
                  (loop [comp []]
                    (let [w (peek (:stack @state))]
                      (swap! state (fn [s]
                                     (-> s
                                         (update :stack pop)
                                         (update :on-stack disj w))))
                      (let [comp' (conj comp w)]
                        (if (= w v)
                          (swap! state update :sccs conj (set comp'))
                          (recur comp'))))))))]
      (doseq [v nodes]
        (when-not (contains? (:indices @state) v)
          (strongconnect v)))
      (:sccs @state))))

(defn stratify-rules
  "Validates stratification and returns bottom-up topological strata `[#{rule-sym ...} ...]`.
   Fails closed with `:unstratifiable-rule-cycle` if any SCC contains a negative dependency edge."
  [parsed-rules]
  (let [by-name (:by-name parsed-rules)
        defined (set (keys by-name))
        edges (for [[rname {:keys [branches]}] by-name
                    {:keys [body]} branches
                    bc body
                    {:keys [dep neg?]} (collect-clause-deps bc false defined)]
                {:from rname :to dep :neg? neg?})
        adj (reduce (fn [m {:keys [from to]}]
                      (update m from (fnil conj #{}) to))
                    (into {} (map (fn [n] [n #{}]) defined))
                    edges)
        sccs (tarjan-sccs (vec (sort defined)) adj)]
    ;; Fail closed if any negative edge stays within the same SCC
    (doseq [scc sccs]
      (when-let [bad-edge (first (filter (fn [{:keys [from to neg?]}]
                                           (and neg? (contains? scc from) (contains? scc to)))
                                         edges))]
        (throw (ex-info (str "Unstratifiable negative recursion cycle involving " (:from bad-edge) " -> " (:to bad-edge))
                        {:error :unstratifiable-rule-cycle
                         :cycle (vec (sort scc))
                         :edge bad-edge}))))
    ;; Determine which strata are recursive (either |scc| > 1 or self-edge exists)
    (mapv (fn [scc]
            (let [recursive? (or (> (count scc) 1)
                                 (let [u (first scc)]
                                   (contains? (get adj u) u)))]
              {:predicates scc
               :recursive? recursive?}))
          sccs)))

(defn empty-rel-index
  "Indexed derived relation storing `:all` (set of tuples) and `:by-first` (`{first-val [tuples...]}`)."
  []
  {:all #{} :by-first {}})

(defn add-tuples-to-index
  "Adds `tuples` to an indexed derived relation, returning `[idx' new-tuples-vec]`."
  [rel-idx tuples]
  (reduce (fn [[idx new-ts] t]
            (if (contains? (:all idx) t)
              [idx new-ts]
              [(-> idx
                   (update :all conj t)
                   (update-in [:by-first (first t)] (fnil conj []) t))
               (conj new-ts t)]))
          [rel-idx []]
          tuples))

(defn tuples->rel-index
  "Builds an indexed derived relation (`{:all :by-first}`) from a collection of tuples."
  [tuples]
  (first (add-tuples-to-index (empty-rel-index) tuples)))

(defn eval-strata
  "Evaluates stratified rule predicates bottom-up using semi-naive fixpoint iteration.
   `eval-body-fn` has signature `(fn [body-clauses rel-map delta-override] -> envs-vec)`.
   Enforces `:max-fixpoint-iterations` and `:max-derived-tuples` hard budgets."
  [parsed-rules strata eval-body-fn opts]
  (let [by-name (:by-name parsed-rules)
        max-iters (long (or (:max-fixpoint-iterations opts) DEFAULT-MAX-FIXPOINT-ITERATIONS))
        max-tuples (long (or (:max-derived-tuples opts) DEFAULT-MAX-DERIVED-TUPLES))
        total-tuples (atom 0)
        check-tuple-cap! (fn [added-n]
                           (let [n (swap! total-tuples + (long added-n))]
                             (when (> n max-tuples)
                               (throw (ex-info "Rule derived tuple budget exceeded"
                                               {:error :query-budget-exceeded
                                                :budget :max-derived-tuples
                                                :derived-tuples n
                                                :max-derived-tuples max-tuples})))))]
    (reduce
     (fn [derived {:keys [predicates recursive?]}]
       (let [init-derived (reduce (fn [m p] (assoc m p (empty-rel-index))) derived predicates)
             ;; Separate base branches (no calls into current stratum) vs recursive branches
             all-branches (for [p predicates
                                b (:branches (get by-name p))]
                            b)
             base-branches (filterv (fn [{:keys [body]}]
                                      (not (some #(and (rule-call-clause? %)
                                                       (contains? predicates (first %)))
                                                 body)))
                                    all-branches)
             rec-branches (filterv (fn [{:keys [body]}]
                                     (some #(and (rule-call-clause? %)
                                                 (contains? predicates (first %)))
                                           body))
                                   all-branches)
             ;; Iteration 0: evaluate base branches
             [derived0 deltas0]
             (reduce (fn [[d-map delta-map] {:keys [name params body]}]
                       (let [envs (eval-body-fn body d-map nil)
                             tuples (mapv (fn [env] (mapv #(get env %) params)) envs)
                             [idx' newly] (add-tuples-to-index (get d-map name) tuples)]
                         (check-tuple-cap! (count newly))
                         [(assoc d-map name idx')
                          (update delta-map name (fnil into []) newly)]))
                     [init-derived {}]
                     base-branches)]
         (if-not recursive?
           derived0
           ;; Semi-naive fixpoint loop
           (loop [iter 1
                  d-map derived0
                  delta-map (into {} (for [[p ts] deltas0 :when (seq ts)]
                                       [p (tuples->rel-index ts)]))]
             (if (empty? delta-map)
               d-map
               (do
                 (when (> iter max-iters)
                   (throw (ex-info "Rule fixpoint iteration budget exceeded"
                                   {:error :query-budget-exceeded
                                    :budget :max-fixpoint-iterations
                                    :iterations iter
                                    :max-fixpoint-iterations max-iters})))
                 (let [[d-map' next-deltas-raw]
                       (reduce
                        (fn [[cur-d cur-nd] {:keys [name params body]}]
                          (let [rec-positions (keep-indexed
                                               (fn [i bc]
                                                 (when (and (rule-call-clause? bc)
                                                            (contains? predicates (first bc))
                                                            (contains? delta-map (first bc)))
                                                   i))
                                               body)]
                            (reduce
                             (fn [[cd cnd] pos-idx]
                               (let [envs (eval-body-fn body cd {:clause-idx pos-idx :delta-map delta-map})
                                     tuples (mapv (fn [env] (mapv #(get env %) params)) envs)
                                     [idx' newly] (add-tuples-to-index (get cd name) tuples)]
                                 (check-tuple-cap! (count newly))
                                 [(assoc cd name idx')
                                  (if (seq newly)
                                    (update cnd name (fnil into []) newly)
                                    cnd)]))
                             [cur-d cur-nd]
                             rec-positions)))
                        [d-map {}]
                        rec-branches)
                       next-delta-map (into {} (for [[p ts] next-deltas-raw :when (seq ts)]
                                                 [p (tuples->rel-index ts)]))]
                   (recur (inc iter) d-map' next-delta-map))))))))
     {}
     strata)))

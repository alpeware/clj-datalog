(ns datalog.btree
  "Pure Sans-IO `.cljc` Persistent B-Tree Sorted Set (Branching Factor 32,
   max 63 keys/node) for `clj-datalog` covering indexes (`HIVE-BIP-002` §2.1).

   Node representation (plain persistent maps for zero-dep JVM/CLJS portability):
   - Leaf:     `{:leaf? true  :keys [...]}`
   - Internal: `{:leaf? false :keys [...] :children [...]}` (count(children) == count(keys) + 1)
   - Tree:     `{:root node :count n}`")

(def ^:const MAX-KEYS
  "Maximum keys per B-tree node (2*t - 1 with t = 32)."
  63)

(def ^:const MID-IDX
  "Split pivot index when a node reaches `MAX-KEYS + 1` keys."
  32)

(defn empty-tree
  "Returns an empty persistent B-tree sorted set."
  []
  {:root {:leaf? true :keys []}
   :count 0})

(defn tree-count
  "Returns the exact number of stored keys in O(1)."
  [tree]
  (long (or (:count tree) 0)))

(defn from-sorted-vec
  "O(N) bottom-up bulk-loader building a canonical balanced persistent B-tree from a
   strictly ascending vector `sorted-ks` with zero key comparisons or node splits."
  [sorted-ks]
  (let [v (vec sorted-ks)
        n (count v)]
    (cond
      (zero? n) (empty-tree)
      (<= n MAX-KEYS) {:root {:leaf? true :keys v} :count n}
      :else
      ;; Partition into alternating [leaf pivot leaf pivot ... leaf]
      (let [leaves-and-pivots
            (loop [i 0
                   acc (transient [])]
              (let [rem-n (- n i)]
                (if (<= rem-n MAX-KEYS)
                  (persistent! (conj! acc {:leaf? true :keys (subvec v i n)}))
                  (let [leaf {:leaf? true :keys (subvec v i (+ i MID-IDX))}
                        piv (nth v (+ i MID-IDX))]
                    (recur (+ i MID-IDX 1) (-> acc (conj! leaf) (conj! piv)))))))]
        ;; Repeatedly fold alternating [node pivot node ...] into internal nodes
        (loop [level leaves-and-pivots]
          (if (= 1 (count level))
            {:root (first level) :count n}
            (let [m (count level)
                  next-level
                  (loop [j 0
                         acc (transient [])]
                    ;; Each internal node takes up to MAX-KEYS pivots (i.e. 2*MAX-KEYS + 1 items)
                    (let [rem-m (- m j)
                          max-items (inc (* 2 MAX-KEYS))]
                      (if (<= rem-m max-items)
                        (let [ks (vec (for [k (range (inc j) m 2)] (nth level k)))
                              cs (vec (for [k (range j m 2)] (nth level k)))]
                          (persistent! (conj! acc {:leaf? false :keys ks :children cs})))
                        (let [take-pivots MID-IDX
                              end-idx (+ j (* 2 take-pivots) 1)
                              ks (vec (for [k (range (inc j) end-idx 2)] (nth level k)))
                              cs (vec (for [k (range j end-idx 2)] (nth level k)))
                              up-piv (nth level end-idx)]
                          (recur (inc end-idx)
                                 (-> acc
                                     (conj! {:leaf? false :keys ks :children cs})
                                     (conj! up-piv)))))))]
              (recur next-level))))))))

(defn- binary-search
  "Returns `[found? idx]` in sorted vector `ks` using `cmp-fn`."
  [ks k cmp-fn]
  (loop [lo 0
         hi (dec (count ks))]
    (if (> lo hi)
      [false lo]
      (let [mid (unsigned-bit-shift-right (+ lo hi) 1)
            c (cmp-fn (nth ks mid) k)]
        (cond
          (zero? c) [true mid]
          (neg? c) (recur (inc mid) hi)
          :else (recur lo (dec mid)))))))

(defn- vec-insert
  [v idx item]
  (into (conj (subvec v 0 idx) item) (subvec v idx)))

(defn- vec-remove
  [v idx]
  (into (subvec v 0 idx) (subvec v (inc idx))))

(defn- split-leaf
  [ks]
  (let [pivot (nth ks MID-IDX)
        left {:leaf? true :keys (subvec ks 0 MID-IDX)}
        right {:leaf? true :keys (subvec ks (inc MID-IDX))}]
    {:split? true :pivot pivot :left left :right right}))

(defn- split-internal
  [ks cs]
  (let [pivot (nth ks MID-IDX)
        left {:leaf? false
              :keys (subvec ks 0 MID-IDX)
              :children (subvec cs 0 (inc MID-IDX))}
        right {:leaf? false
               :keys (subvec ks (inc MID-IDX))
               :children (subvec cs (inc MID-IDX))}]
    {:split? true :pivot pivot :left left :right right}))

(defn- insert-node
  "Returns `{:node n :inserted? bool}` or `{:split? true :pivot p :left l :right r :inserted? true}`."
  [node k cmp-fn]
  (let [ks (:keys node)
        [found? idx] (binary-search ks k cmp-fn)]
    (if (:leaf? node)
      (if found?
        {:node (assoc node :keys (assoc ks idx k)) :inserted? false}
        (let [ks' (vec-insert ks idx k)]
          (if (> (count ks') MAX-KEYS)
            (assoc (split-leaf ks') :inserted? true)
            {:node {:leaf? true :keys ks'} :inserted? true})))
      (if found?
        {:node (assoc node :keys (assoc ks idx k)) :inserted? false}
        (let [cs (:children node)
              res (insert-node (nth cs idx) k cmp-fn)]
          (if (:split? res)
            (let [ks' (vec-insert ks idx (:pivot res))
                  cs' (-> cs
                          (assoc idx (:left res))
                          (vec-insert (inc idx) (:right res)))]
              (if (> (count ks') MAX-KEYS)
                (assoc (split-internal ks' cs') :inserted? true)
                {:node {:leaf? false :keys ks' :children cs'} :inserted? true}))
            {:node (assoc node :children (assoc cs idx (:node res)))
             :inserted? (:inserted? res)}))))))

(defn insert
  "Inserts `k` into persistent B-tree `tree` (replacing any equal key per `cmp-fn`)."
  [tree k cmp-fn]
  (let [res (insert-node (:root tree) k cmp-fn)
        new-count (if (:inserted? res) (inc (long (:count tree))) (long (:count tree)))]
    (if (:split? res)
      {:root {:leaf? false
              :keys [(:pivot res)]
              :children [(:left res) (:right res)]}
       :count new-count}
      {:root (:node res)
       :count new-count})))

(defn- pop-min-node
  "Removes and returns `[min-k new-node]` from `node`, or `[nil node]` if `node`
   is completely empty. Never drops unrelated live pivot keys."
  [node]
  (if (:leaf? node)
    (let [ks (:keys node)]
      (if (empty? ks)
        [nil node]
        [(first ks) {:leaf? true :keys (subvec ks 1)}]))
    (let [cs (:children node)
          ks (:keys node)
          [min-k new-c0] (pop-min-node (first cs))]
      (if (some? min-k)
        [min-k (assoc node :children (assoc cs 0 new-c0))]
        ;; Leftmost child subtree was completely empty:
        ;; `(first ks)` is the minimum key of this internal node.
        (if (seq ks)
          (let [next-node (if (= 1 (count ks))
                            (second cs)
                            {:leaf? false
                             :keys (subvec ks 1)
                             :children (subvec cs 1)})]
            [(first ks) next-node])
          [nil {:leaf? true :keys []}])))))

(defn- remove-node
  "Returns `[new-node removed?]`."
  [node k cmp-fn]
  (let [ks (:keys node)
        [found? idx] (binary-search ks k cmp-fn)]
    (if (:leaf? node)
      (if-not found?
        [node false]
        [{:leaf? true :keys (vec-remove ks idx)} true])
      (let [cs (:children node)]
        (if found?
          (let [right-child (nth cs (inc idx))
                [succ new-right] (pop-min-node right-child)]
            (if (nil? succ)
              (let [ks' (vec-remove ks idx)
                    cs' (vec-remove cs (inc idx))]
                (if (empty? ks')
                  [(first cs') true]
                  [{:leaf? false :keys ks' :children cs'} true]))
              [{:leaf? false
                :keys (assoc ks idx succ)
                :children (assoc cs (inc idx) new-right)}
               true]))
          (let [[new-child removed?] (remove-node (nth cs idx) k cmp-fn)]
            (if-not removed?
              [node false]
              [(assoc node :children (assoc cs idx new-child)) true])))))))

(defn remove-key
  "Removes `k` from persistent B-tree `tree` if present."
  [tree k cmp-fn]
  (let [[root' removed?] (remove-node (:root tree) k cmp-fn)]
    (if-not removed?
      tree
      (let [final-root (if (and (not (:leaf? root')) (empty? (:keys root')))
                         (first (:children root'))
                         root')]
        {:root (or final-root {:leaf? true :keys []})
         :count (max 0 (dec (long (:count tree))))}))))

(defn lookup
  "Returns the stored key equal to `k` under `cmp-fn`, or `nil`."
  [tree k cmp-fn]
  (loop [node (:root tree)]
    (let [ks (:keys node)
          [found? idx] (binary-search ks k cmp-fn)]
      (cond
        found? (nth ks idx)
        (:leaf? node) nil
        :else (recur (nth (:children node) idx))))))

(defn- range-node
  [node lo hi cmp-fn acc]
  (let [ks (:keys node)
        n (count ks)]
    (if (:leaf? node)
      (let [[_ start] (binary-search ks lo cmp-fn)]
        (loop [i start
               out acc]
          (if (< i n)
            (let [k (nth ks i)]
              (if (<= (cmp-fn k hi) 0)
                (recur (inc i) (conj! out k))
                out))
            out)))
      (let [cs (:children node)
            [_ start] (binary-search ks lo cmp-fn)]
        (loop [i start
               out (range-node (nth cs start) lo hi cmp-fn acc)]
          (if (< i n)
            (let [k (nth ks i)]
              (if (<= (cmp-fn k hi) 0)
                (recur (inc i)
                       (range-node (nth cs (inc i)) lo hi cmp-fn (conj! out k)))
                out))
            out))))))

(defn range-slice
  "Returns a persistent vector of all keys `k` with `lo <= k <= hi` in sorted order."
  [tree lo hi cmp-fn]
  (if (pos? (cmp-fn lo hi))
    []
    (persistent! (range-node (:root tree) lo hi cmp-fn (transient [])))))

(defn- collect-node
  [node acc]
  (let [ks (:keys node)]
    (if (:leaf? node)
      (reduce conj! acc ks)
      (let [cs (:children node)
            n (count ks)]
        (loop [i 0
               out (collect-node (first cs) acc)]
          (if (< i n)
            (recur (inc i)
                   (collect-node (nth cs (inc i)) (conj! out (nth ks i))))
            out))))))

(defn to-vec
  "Returns all keys in sorted order as a vector."
  [tree]
  (persistent! (collect-node (:root tree) (transient []))))

(defn- node-stats
  [node]
  (if (:leaf? node)
    {:nodes 1 :slots (count (:keys node))}
    (reduce (fn [acc c]
              (let [s (node-stats c)]
                {:nodes (+ (:nodes acc) (:nodes s))
                 :slots (+ (:slots acc) (:slots s))}))
            {:nodes 1 :slots (+ (count (:keys node)) (count (:children node)))}
            (:children node))))

(defn estimate-tree-bytes
  "Deterministic structural byte estimate for a B-tree index (nodes + pointer slots)."
  [tree]
  (let [{:keys [nodes slots]} (node-stats (:root tree))]
    ;; ~96 B per B-tree node map + ~8 B per pointer slot
    (+ (* 96 (long nodes)) (* 8 (long slots)))))

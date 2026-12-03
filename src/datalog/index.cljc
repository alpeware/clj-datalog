(ns datalog.index
  "Pure Sans-IO `.cljc` Covering B-Tree Indexes (`EAVT`, `AEVT`, `AVET`) for `clj-datalog`
   (`HIVE-BIP-002` §§1–2).

   Enforces:
   - Canonical numeric normalization (`±2^53`, `:non-canonical-number` rejection)
   - Reserved `:bitecho/*` attribute guard (`:reserved-attr-rejected`)
   - BIP-028 true-copy byte hygiene & DB-level `:max-datoms` / `:max-index-bytes-est` caps
   - Deterministic LWW tie-breaking on tagged causal `tx` for `:db.cardinality/one`."
  (:require [datalog.btree :as btree]
            [datalog.compare :as cmp]))

(def ^:const DEFAULT-MAX-DATOMS
  "Default DB-level live datom cap (`HIVE-BIP-002` §2.2)."
  250000)

(def ^:const DEFAULT-MAX-INDEX-BYTES
  "Default DB-level estimated index byte cap (128 MiB)."
  (* 128 1024 1024))

(def ^:const DEFAULT-MAX-STRING-BYTES
  "Default maximum UTF-8 byte length per projected datom value (`HIVE-BIP-002` §1.2)."
  16384)

(def ^:const DEFAULT-MAX-SHRED-DEPTH
  "Maximum nested vector recursion depth during projection (`HIVE-BIP-002` §1.2, Axiom L2)."
  8)

(def ^:const DEFAULT-MAX-DATOMS-PER-BLOB
  "Maximum datoms permitted in a single projected map/blob (`HIVE-BIP-002` §1.2, Axiom L2)."
  4096)

(def ^:private MIN-SENTINEL nil)
(def ^:private MAX-SENTINEL cmp/MAX-SENTINEL)

(defn compare-eavt
  "Comparator for `EAVT` datom vectors `[e a v tx]`."
  [d1 d2]
  (cmp/compare-values d1 d2))

(defn compare-aevt
  "Comparator for `AEVT` index keys `[a e v tx]`."
  [k1 k2]
  (cmp/compare-values k1 k2))

(defn compare-avet
  "Comparator for `AVET` index keys `[a v e tx]`."
  [k1 k2]
  (cmp/compare-values k1 k2))

(defn init-db
  "Initializes an empty pure `clj-datalog` database with 3 covering B-tree indexes."
  ([] (init-db {}))
  ([opts]
   {:eavt (btree/empty-tree)
    :aevt (btree/empty-tree)
    :avet (btree/empty-tree)
    :schema (or (:schema opts) {})
    :value-bytes-est 0
    :max-datoms (long (or (:max-datoms opts) DEFAULT-MAX-DATOMS))
    :max-index-bytes-est (long (or (:max-index-bytes-est opts) DEFAULT-MAX-INDEX-BYTES))
    :streams {}
    :diagnostics {:reserved-attr-rejected 0
                  :non-canonical-number 0
                  :projection-blob-rejected 0
                  :db-capacity-exceeded 0}}))

(defn datom-count
  "Returns total live datoms in O(1)."
  [db]
  (btree/tree-count (:eavt db)))

(defn- estimate-value-bytes
  [v]
  (cond
    (nil? v) 0
    (boolean? v) 1
    (number? v) 8
    (string? v) (count v)
    (keyword? v) (+ (count (or (namespace v) "")) (count (name v)) 2)
    (symbol? v) (+ (count (or (namespace v) "")) (count (name v)) 2)
    (cmp/bytes? v) #?(:clj (alength ^bytes v) :cljs (.-byteLength v))
    (vector? v) (reduce + 16 (map estimate-value-bytes v))
    :else 32))

(defn- utf8-byte-length
  [^String s]
  #?(:clj (alength (.getBytes s java.nio.charset.StandardCharsets/UTF_8))
     :cljs (.-byteLength (.encode (js/TextEncoder.) s))))

(defn- sanitize-value
  ([v] (sanitize-value v 0))
  ([v depth]
   (cond
     (> (long depth) DEFAULT-MAX-SHRED-DEPTH)
     {:ok? false :error :projection-blob-rejected}

     (number? v)
     (cmp/canonicalize-number v)

     (string? v)
     (if (> (utf8-byte-length v) DEFAULT-MAX-STRING-BYTES)
       {:ok? false :error :projection-blob-rejected}
       {:ok? true :value v})

     (cmp/bytes? v)
     {:ok? true :value (cmp/copy-bytes v)}

     (vector? v)
     (if (>= (long depth) DEFAULT-MAX-SHRED-DEPTH)
       {:ok? false :error :projection-blob-rejected}
       (reduce (fn [acc item]
                 (if-not (:ok? acc)
                   (reduced acc)
                   (let [r (sanitize-value item (inc (long depth)))]
                     (if (:ok? r)
                       (update acc :value conj (:value r))
                       (reduced r)))))
               {:ok? true :value []}
               v))

     :else
     {:ok? true :value v})))

(defn- insert-datom-raw
  [db [e a v tx :as datom]]
  (let [v-bytes (+ (estimate-value-bytes e) (estimate-value-bytes v) 48)]
    (-> db
        (update :eavt btree/insert datom compare-eavt)
        (update :aevt btree/insert [a e v tx] compare-aevt)
        (update :avet btree/insert [a v e tx] compare-avet)
        (update :value-bytes-est + v-bytes))))

(defn- remove-datom-raw
  [db [e a v tx :as datom]]
  (let [v-bytes (+ (estimate-value-bytes e) (estimate-value-bytes v) 48)]
    (-> db
        (update :eavt btree/remove-key datom compare-eavt)
        (update :aevt btree/remove-key [a e v tx] compare-aevt)
        (update :avet btree/remove-key [a v e tx] compare-avet)
        (update :value-bytes-est #(max 0 (- (long %) v-bytes))))))

(defn eavt-lookup
  "Returns all live datoms `[e a v tx]` matching entity `e` and attribute `a`."
  [db e a]
  (btree/range-slice (:eavt db)
                     [e a MIN-SENTINEL MIN-SENTINEL]
                     [e a MAX-SENTINEL MAX-SENTINEL]
                     compare-eavt))

(defn avet-lookup
  "Returns all live `[a v e tx]` tuples matching attribute `a` and value `v`."
  [db a v]
  (btree/range-slice (:avet db)
                     [a v MIN-SENTINEL MIN-SENTINEL]
                     [a v MAX-SENTINEL MAX-SENTINEL]
                     compare-avet))

(defn lookup-val
  "Point lookup returning the current value for `(e, a)`, or `nil`."
  [db e a]
  (when-let [d (first (eavt-lookup db e a))]
    (nth d 2)))

(defn retract-entity
  "Purely removes all live datoms for entity `e` from EAVT, AEVT, and AVET,
   decrementing `:value-bytes-est` symmetrically."
  [db e]
  (let [datoms (btree/range-slice (:eavt db)
                                  [e MIN-SENTINEL MIN-SENTINEL MIN-SENTINEL]
                                  [e MAX-SENTINEL MAX-SENTINEL MAX-SENTINEL]
                                  compare-eavt)]
    (if (empty? datoms)
      db
      (reduce remove-datom-raw db datoms))))

(defn db-memory-attribution
  "Returns BIP-028 memory attribution for a `clj-datalog` database."
  [db]
  (let [idx-bytes (+ (btree/estimate-tree-bytes (:eavt db))
                     (btree/estimate-tree-bytes (:aevt db))
                     (btree/estimate-tree-bytes (:avet db))
                     (long (or (:value-bytes-est db) 0)))]
    {:datom-count (datom-count db)
     :index-bytes-est idx-bytes
     :streams-count (count (:streams db))
     :diagnostics (:diagnostics db)}))

(defn assert-datom
  "Purely asserts `[e a v tx]` into `db`, enforcing reserved `:bitecho/*` guard,
   canonical numbers, DB-level bounds, and LWW `:db.cardinality/one` tie-breaking."
  ([db e a v tx]
   (assert-datom db e a v tx {:allow-reserved? false}))
  ([db e a v tx {:keys [allow-reserved?]}]
   (cond
     (and (not allow-reserved?) (keyword? a) (= "bitecho" (namespace a)))
     {:ok? false
      :error :reserved-attr-rejected
      :db (update-in db [:diagnostics :reserved-attr-rejected] (fnil inc 0))}

     (>= (datom-count db) (:max-datoms db))
     {:ok? false
      :error :db-capacity-exceeded
      :db (update-in db [:diagnostics :db-capacity-exceeded] (fnil inc 0))}

     (>= (:index-bytes-est (db-memory-attribution db)) (:max-index-bytes-est db))
     {:ok? false
      :error :db-capacity-exceeded
      :db (update-in db [:diagnostics :db-capacity-exceeded] (fnil inc 0))}

     :else
     (let [sv (sanitize-value v)]
       (if-not (:ok? sv)
         {:ok? false
          :error (:error sv)
          :db (update-in db [:diagnostics (:error sv)] (fnil inc 0))}
         (let [v' (:value sv)
               many? (= :db.cardinality/many (get-in db [:schema a :db/cardinality]))
               existing (when-not many? (eavt-lookup db e a))]
           (if (and (not many?) (seq existing))
             (let [cur (first existing)
                   cur-tx (nth cur 3)]
               (if (>= (cmp/compare-values tx cur-tx) 0)
                 {:ok? true :db (-> db (remove-datom-raw cur) (insert-datom-raw [e a v' tx]))}
                 {:ok? true :db db}))
             {:ok? true :db (insert-datom-raw db [e a v' tx])})))))))

(defn transact-map
  "Projects a flat entity attribute map `{a v ...}` for entity `e` at causal `tx`.
   Enforces `DEFAULT-MAX-DATOMS-PER-BLOB` (4,096) loudly (Axiom L2)."
  [db e attr-map tx]
  (if (> (count attr-map) DEFAULT-MAX-DATOMS-PER-BLOB)
    {:db (update-in db [:diagnostics :projection-blob-rejected] (fnil inc 0))
     :rejected [{:attr :* :error :projection-blob-rejected :count (count attr-map)}]}
    (reduce (fn [{:keys [db rejected]} [a v]]
              (if (nil? v)
                {:db db :rejected rejected}
                (let [r (assert-datom db e a v tx)]
                  {:db (:db r)
                   :rejected (if (:ok? r) rejected (conj rejected {:attr a :error (:error r)}))})))
            {:db db :rejected []}
            attr-map)))

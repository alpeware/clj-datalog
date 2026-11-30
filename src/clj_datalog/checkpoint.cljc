(ns clj-datalog.checkpoint
  "Pure Sans-IO `.cljc` E2EE Index Checkpoint Codec & Basis Verifier (`HIVE-BIP-002-B` §2.2).

   - Zero external deps (canonical EDN + optional gzip handled by boundary shell)
   - Strict `:checkpoint/version` guard (`F5`) & `:codec ∈ #{:edn :edn+gzip}` (Twin Catch #2)
   - Plaintext SHA-256 computed over uncompressed canonical EDN and re-verified on decode
   - Strict `F1` basis preservation: partial checkpoints NEVER promote to `:complete-history? true`
   - Every failure returns `{:ok? false :error ... :diagnose {:reason ... :fallback :genesis-replay}}`."
  (:require [clj-datalog.btree :as btree]
            [clj-datalog.index :as idx]
            [clj-datalog.storage :as storage]
            #?(:clj [clojure.edn :as edn]
               :cljs [cljs.reader :as edn])))

(def ^:const CHECKPOINT-VERSION
  "Current canonical checkpoint wire format version. Must bump on any codec-breaking change (F5)."
  1)

(def SUPPORTED-CODECS
  "Closed set of supported checkpoint codecs (Twin Catch #2)."
  #{:edn :edn+gzip})

(defn canonical-sha256
  "Computes lowercase 64-hex SHA-256 over uncompressed canonical UTF-8 string `s`."
  [s]
  (storage/sha256-hex (str s)))

(defn compute-schema-hash
  "Computes deterministic SHA-256 hash of a normalized schema map."
  [schema]
  (let [normalized (into (sorted-map)
                         (for [[k v] (or schema {})]
                           [k (if (map? v) (into (sorted-map) v) v)]))]
    (canonical-sha256 (pr-str normalized))))

(defn build-aad-map
  "Builds canonical AAD metadata binding stream IDs, seq ranges, version, codec, schema hash,
   and Merkle roots (Twin Catch #2)."
  [manifest]
  (let [streams (or (:checkpoint/streams manifest) {})
        stream-ids (vec (sort (keys streams)))]
    {:version (:checkpoint/version manifest)
     :codec (:checkpoint/codec manifest)
     :schema-hash (:checkpoint/schema-hash manifest)
     :stream-ids stream-ids
     :seq-ranges (mapv #(get-in streams [% :seq-range]) stream-ids)
     :merkle-roots (mapv #(get-in streams [% :merkle-root]) stream-ids)}))

(defn encode-checkpoint
  "Encodes `db` into a canonical checkpoint manifest + uncompressed canonical EDN +
   plaintext SHA-256 + canonical AAD map. Fails closed on unsupported `:codec`."
  ([db]
   (encode-checkpoint db {:codec :edn+gzip}))
  ([db {:keys [codec] :or {codec :edn+gzip}}]
   (if-not (contains? SUPPORTED-CODECS codec)
     {:ok? false
      :error :unsupported-checkpoint-codec
      :codec codec
      :supported SUPPORTED-CODECS}
     (let [datoms (btree/to-vec (:eavt db))
           streams (into (sorted-map) (or (:streams db) {}))
           manifest {:checkpoint/version CHECKPOINT-VERSION
                     :checkpoint/codec codec
                     :checkpoint/schema-hash (compute-schema-hash (:schema db))
                     :checkpoint/streams streams
                     :checkpoint/datoms datoms
                     :checkpoint/datom-count (count datoms)}
           canonical-edn (pr-str manifest)
           plaintext-sha256 (canonical-sha256 canonical-edn)
           aad-map (build-aad-map manifest)]
       {:ok? true
        :manifest manifest
        :canonical-edn canonical-edn
        :plaintext-sha256 plaintext-sha256
        :aad-map aad-map}))))

(defn- fail-diagnose
  [reason detail]
  (merge {:ok? false
          :error reason
          :diagnose {:reason reason :fallback :genesis-replay}}
         detail))

(defn- bulk-load-verified-datoms
  "Loads canonical post-LWW datoms from a verified checkpoint into a fresh DB while
   enforcing `:max-datoms` and `:max-index-bytes-est` capacity bounds."
  [datoms schema db-opts]
  (let [db0 (idx/init-db (assoc (or db-opts {}) :schema (or schema {})))
        max-d (:max-datoms db0)
        max-b (:max-index-bytes-est db0)
        n (count datoms)]
    (if (> n max-d)
      (fail-diagnose :db-capacity-exceeded {:datom-count n :max-datoms max-d})
      (let [est-bytes (* n 134)]
        (if (> est-bytes max-b)
          (fail-diagnose :db-capacity-exceeded {:index-bytes-est est-bytes :max-index-bytes-est max-b})
          (let [eavt (btree/from-sorted-vec datoms)
                aevt (btree/from-sorted-vec (sort idx/compare-aevt (mapv (fn [[e a v tx]] [a e v tx]) datoms)))
                avet (btree/from-sorted-vec (sort idx/compare-avet (mapv (fn [[e a v tx]] [a v e tx]) datoms)))]
            {:ok? true
             :db (assoc db0
                        :eavt eavt
                        :aevt aevt
                        :avet avet
                        :index-bytes-est est-bytes)}))))))

(defn restore-checkpoint
  "Verifies and restores a checkpoint from uncompressed `canonical-edn`.
   Enforces:
   - Plaintext SHA-256 re-hash verification
   - Strict `:checkpoint/version` == `CHECKPOINT-VERSION` (`F5`)
   - `:checkpoint/codec` in `SUPPORTED-CODECS`
   - `:checkpoint/schema-hash` match against `:expected-schema`
   - `:checkpoint/datom-count` integrity
   - Strict `F1` basis preservation (`:genesis-contiguous?` & `:missing-cids` never promoted)."
  [{:keys [canonical-edn expected-plaintext-sha256 expected-schema db-opts]}]
  (let [actual-hash (canonical-sha256 canonical-edn)]
    (if (and expected-plaintext-sha256 (not= actual-hash expected-plaintext-sha256))
      (fail-diagnose :checkpoint-plaintext-hash-mismatch
                     {:expected expected-plaintext-sha256 :actual actual-hash})
      (let [m (try
                (edn/read-string canonical-edn)
                (catch #?(:clj Exception :cljs :default) e
                  {:__parse-error (.getMessage e)}))]
        (cond
          (or (not (map? m)) (:__parse-error m))
          (fail-diagnose :checkpoint-corrupt-edn {:message (:__parse-error m)})

          (not= (:checkpoint/version m) CHECKPOINT-VERSION)
          (fail-diagnose :unsupported-checkpoint-version
                         {:expected CHECKPOINT-VERSION :actual (:checkpoint/version m)})

          (not (contains? SUPPORTED-CODECS (:checkpoint/codec m)))
          (fail-diagnose :unsupported-checkpoint-codec
                         {:codec (:checkpoint/codec m) :supported SUPPORTED-CODECS})

          (not= (:checkpoint/schema-hash m) (compute-schema-hash expected-schema))
          (fail-diagnose :checkpoint-schema-mismatch
                         {:expected (compute-schema-hash expected-schema)
                          :actual (:checkpoint/schema-hash m)})

          (or (not (vector? (:checkpoint/datoms m)))
              (not= (:checkpoint/datom-count m) (count (:checkpoint/datoms m))))
          (fail-diagnose :checkpoint-corrupt-count
                         {:declared (:checkpoint/datom-count m)
                          :actual (if (coll? (:checkpoint/datoms m)) (count (:checkpoint/datoms m)) -1)})

          :else
          (let [loaded (bulk-load-verified-datoms (:checkpoint/datoms m) expected-schema db-opts)]
            (if-not (:ok? loaded)
              loaded
              ;; F1: preserve :streams verbatim — NEVER promote a partial checkpoint to complete
              {:ok? true
               :db (assoc (:db loaded) :streams (or (:checkpoint/streams m) {}))
               :manifest-meta (dissoc m :checkpoint/datoms)})))))))

(defn verify-delta-compatibility
  "Verifies that `delta-entries` cleanly extend `stream-id` from the restored checkpoint's
   `to-seq` with zero gaps. Fails closed with `:checkpoint-basis-mismatch` on divergence or gap,
   and preserves `:genesis-contiguous?` from the checkpoint (`F1`)."
  [restored-db stream-id delta-entries]
  (let [cp-stream (get-in restored-db [:streams stream-id])]
    (if-not cp-stream
      (fail-diagnose :checkpoint-basis-mismatch {:stream-id stream-id :reason :stream-not-in-checkpoint})
      (let [[cp-from cp-to] (:seq-range cp-stream)
            seqs (mapv :seq delta-entries)]
        (cond
          (empty? seqs)
          {:ok? true
           :new-seq-range [cp-from cp-to]
           :genesis-contiguous? (boolean (:genesis-contiguous? cp-stream))}

          (not= (first seqs) (inc (long cp-to)))
          (fail-diagnose :checkpoint-basis-mismatch
                         {:stream-id stream-id
                          :expected-next-seq (inc (long cp-to))
                          :actual-first-seq (first seqs)})

          (not= seqs (vec (range (first seqs) (+ (first seqs) (count seqs)))))
          (fail-diagnose :checkpoint-basis-mismatch
                         {:stream-id stream-id
                          :reason :non-contiguous-delta-seqs
                          :seqs seqs})

          :else
          {:ok? true
           :new-seq-range [cp-from (peek seqs)]
           :genesis-contiguous? (boolean (:genesis-contiguous? cp-stream))})))))

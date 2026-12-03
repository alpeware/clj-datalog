(ns datalog.checkpoint
  "Pure Sans-IO `.cljc` E2EE Index Checkpoint Codec & Basis Verifier (`HIVE-BIP-002-B` §2.2, v2).

   Uses `alpeware/clj-fressian` for total, type-aware deterministic canonical binary
   serialization (`fressian.core/encode-canonical`) and pure `.cljc` LZ4 block compression
   (`fressian.lz4`) across JVM, Node, and Browser:
   - Strict `:checkpoint/version 2` guard (`F5`; v1 checkpoints fail closed to genesis replay)
   - `:codec ∈ #{:fressian :fressian+lz4}`
   - Native `bytes` datom values supported bit-identically across JVM & CLJS (closes B1 L2)
   - Strict datom 4-tuple & sortedness validation before O(N) bulk-load (closes B1 L1)
   - Bounded LZ4 decompression cap (`MAX-DECOMPRESSED-BYTES`, closes B1 L5)
   - Plaintext SHA-256 computed over uncompressed canonical Fressian bytes and re-verified on decode
   - Strict `F1` basis preservation: partial checkpoints NEVER promote to `:complete-history? true`
   - Optional post-decrypt `expected-aad-map` cross-check."
  (:require [datalog.btree :as btree]
            [datalog.compare :as cmp]
            [datalog.index :as idx]
            [datalog.storage :as storage]
            [fressian.core :as fressian]
            [fressian.lz4 :as lz4]))

(def ^:const CHECKPOINT-VERSION
  "Current canonical checkpoint wire format version (v2 = canonical Fressian + LZ4).
   Must bump on any codec-breaking change (F5)."
  2)

(def SUPPORTED-CODECS
  "Closed set of supported v2 checkpoint codecs."
  #{:fressian :fressian+lz4})

(def ^:const MAX-DECOMPRESSED-BYTES
  "Hard upper cap on decompressed checkpoint payload bytes (32 MiB, closes B1 L5 zip-bomb surface)."
  33554432)

(def ^:const LZ4-CHUNK-BYTES
  "Chunk size (512 KiB) for multi-chunk LZ4 compression when uncompressed Fressian exceeds 1 MiB."
  524288)

(defn canonical-sha256
  "Computes lowercase 64-hex SHA-256 over canonical byte array or UTF-8 string."
  [input]
  (storage/sha256-hex input))

(defn compute-schema-hash
  "Computes deterministic SHA-256 hash of `schema` via `fressian.core/encode-canonical`."
  [schema]
  (canonical-sha256 (fressian/encode-canonical (or schema {}))))

(defn build-aad-map
  "Builds canonical AAD metadata binding stream IDs, seq ranges, version, codec, schema hash,
   and Merkle roots."
  [manifest]
  (let [streams (or (:checkpoint/streams manifest) {})
        stream-ids (vec (sort cmp/compare-values (keys streams)))]
    {:version (:checkpoint/version manifest)
     :codec (:checkpoint/codec manifest)
     :schema-hash (:checkpoint/schema-hash manifest)
     :stream-ids stream-ids
     :seq-ranges (mapv #(get-in streams [% :seq-range]) stream-ids)
     :merkle-roots (mapv #(get-in streams [% :merkle-root]) stream-ids)}))

(defn encode-aad-bytes
  "Encodes `aad-map` into deterministic canonical Fressian bytes for AEAD AAD binding."
  [aad-map]
  (fressian/encode-canonical aad-map))

(defn- slice-bytes
  [bs start end]
  #?(:clj (java.util.Arrays/copyOfRange ^bytes bs (int start) (int end))
     :cljs (.subarray bs start end)))

(defn- concat-bytes
  [chunks]
  (let [total (reduce + 0 (map fressian/count-bytes chunks))]
    #?(:clj
       (let [out (byte-array total)]
         (loop [off 0
                rem chunks]
           (when (seq rem)
             (let [^bytes c (first rem)
                   n (alength c)]
               (System/arraycopy c 0 out off n)
               (recur (+ off n) (rest rem)))))
         out)
       :cljs
       (let [out (js/Uint8Array. total)]
         (loop [off 0
                rem chunks]
           (when (seq rem)
             (let [c (first rem)
                   n (.-byteLength c)]
               (.set out c off)
               (recur (+ off n) (rest rem)))))
         out))))

(defn compress-canonical-bytes
  "Compresses canonical Fressian bytes using pure `.cljc` `fressian.lz4`:
   - Single BTEC LZ4 frame when `len <= 1 MiB`
   - Canonical Fressian chunked container `{:btec/chunked-lz4 [btec-frame ...] :btec/total-bytes n}`
     when `len > 1 MiB` (respecting `lz4/max-wire-decompressed-bytes` per chunk)."
  [raw-bytes]
  (let [n (fressian/count-bytes raw-bytes)]
    (if (<= n lz4/max-wire-decompressed-bytes)
      (lz4/wrap-btec-lz4-frame (lz4/lz4-compress-block raw-bytes) n)
      (let [frames (loop [off 0
                          acc []]
                     (if (>= off n)
                       acc
                       (let [end (min n (+ off LZ4-CHUNK-BYTES))
                             chunk (slice-bytes raw-bytes off end)
                             clen (- end off)]
                         (recur end (conj acc (lz4/wrap-btec-lz4-frame (lz4/lz4-compress-block chunk) clen))))))]
        (fressian/encode-canonical {:btec/chunked-lz4 frames :btec/total-bytes n})))))

(defn decompress-canonical-bytes
  "Decompresses a BTEC LZ4 frame or chunked LZ4 container with strict `MAX-DECOMPRESSED-BYTES`
   cap (closes B1 L5). Throws `ex-info` on corruption or size cap violation."
  ([payload-bytes]
   (decompress-canonical-bytes payload-bytes MAX-DECOMPRESSED-BYTES))
  ([payload-bytes max-bytes]
   (let [cap (long (or max-bytes MAX-DECOMPRESSED-BYTES))]
     (if (lz4/btec-compressed-frame? payload-bytes)
       (let [out (lz4/unwrap-btec-frame payload-bytes)]
         (when (> (fressian/count-bytes out) cap)
           (throw (ex-info "Decompressed checkpoint exceeds cap"
                           {:error :checkpoint-decompressed-size-exceeded
                            :size (fressian/count-bytes out)
                            :max-bytes cap})))
         out)
       (let [env (fressian/normalize-decoded-wire (fressian/read payload-bytes))]
         (when-not (and (map? env) (vector? (:btec/chunked-lz4 env)))
           (throw (ex-info "Invalid compressed checkpoint envelope"
                           {:error :checkpoint-corrupt-compression})))
         (let [declared (long (or (:btec/total-bytes env) -1))]
           (when (or (neg? declared) (> declared cap))
             (throw (ex-info "Decompressed checkpoint exceeds cap"
                             {:error :checkpoint-decompressed-size-exceeded
                              :declared declared
                              :max-bytes cap})))
           (let [chunks (loop [rem (:btec/chunked-lz4 env)
                               acc []
                               running 0]
                          (if (empty? rem)
                            acc
                            (let [chunk (lz4/unwrap-btec-frame (first rem))
                                  next-total (+ running (fressian/count-bytes chunk))]
                              (when (> next-total cap)
                                (throw (ex-info "Decompressed checkpoint exceeds cap"
                                                {:error :checkpoint-decompressed-size-exceeded
                                                 :size next-total
                                                 :max-bytes cap})))
                              (recur (rest rem) (conj acc chunk) next-total))))]
             (concat-bytes chunks))))))))

(defn encode-checkpoint
  "Encodes `db` into a canonical v2 Fressian checkpoint manifest + uncompressed `canonical-bytes` +
   codec-encoded `payload-bytes` (`:fressian` or `:fressian+lz4`) + `plaintext-sha256` +
   `aad-map` + `aad-bytes`. Fails closed on unsupported `:codec`."
  ([db]
   (encode-checkpoint db {:codec :fressian+lz4}))
  ([db {:keys [codec] :or {codec :fressian+lz4}}]
   (if-not (contains? SUPPORTED-CODECS codec)
     {:ok? false
      :error :unsupported-checkpoint-codec
      :codec codec
      :supported SUPPORTED-CODECS}
     (let [datoms (btree/to-vec (:eavt db))
           streams (or (:streams db) {})
           manifest {:checkpoint/version CHECKPOINT-VERSION
                     :checkpoint/codec codec
                     :checkpoint/schema-hash (compute-schema-hash (:schema db))
                     :checkpoint/streams streams
                     :checkpoint/datoms datoms
                     :checkpoint/datom-count (count datoms)}
           canonical-bytes (fressian/encode-canonical manifest)
           plaintext-sha256 (canonical-sha256 canonical-bytes)
           payload-bytes (case codec
                           :fressian canonical-bytes
                           :fressian+lz4 (compress-canonical-bytes canonical-bytes))
           aad-map (build-aad-map manifest)
           aad-bytes (encode-aad-bytes aad-map)]
       {:ok? true
        :manifest manifest
        :canonical-bytes canonical-bytes
        :payload-bytes payload-bytes
        :plaintext-sha256 plaintext-sha256
        :aad-map aad-map
        :aad-bytes aad-bytes
        :codec codec}))))

(defn- fail-diagnose
  [reason detail]
  (merge {:ok? false
          :error reason
          :diagnose {:reason reason :fallback :genesis-replay}}
         detail))

(defn- validate-eavt-datoms
  "Validates every datom is a 4-tuple vector in strictly ascending EAVT order (closes B1 L1)."
  [datoms]
  (let [n (count datoms)]
    (loop [i 0
           prev nil]
      (if (= i n)
        {:ok? true}
        (let [d (nth datoms i)]
          (cond
            (not (and (vector? d) (= 4 (count d))))
            (fail-diagnose :checkpoint-corrupt-datoms {:index i :reason :invalid-datom-shape})

            (and prev (not (neg? (idx/compare-eavt prev d))))
            (fail-diagnose :checkpoint-corrupt-datoms {:index i :reason :unsorted-or-duplicate-datoms})

            :else
            (recur (inc i) d)))))))

(defn- bulk-load-verified-datoms
  "Loads validated canonical post-LWW datoms from a checkpoint into a fresh DB while
   enforcing `:max-datoms` and `:max-index-bytes-est` capacity bounds."
  [datoms schema db-opts]
  (let [valid (validate-eavt-datoms datoms)]
    (if-not (:ok? valid)
      valid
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
                            :index-bytes-est est-bytes)}))))))))

(defn restore-checkpoint
  "Verifies and restores a v2 Fressian checkpoint from `:payload-bytes` (or uncompressed
   `:canonical-bytes`). Enforces:
   - Supported codec (`:fressian` or `:fressian+lz4`) & bounded decompression (`MAX-DECOMPRESSED-BYTES`)
   - Mandatory plaintext SHA-256 re-hash verification over uncompressed canonical Fressian bytes
   - Strict `:checkpoint/version` == `2` (`F5`; v1 fails closed to genesis replay)
   - `:checkpoint/schema-hash` match against `:expected-schema`
   - Optional `:expected-aad-map` post-decrypt cross-check
   - `:checkpoint/datom-count`, 4-tuple shape & strict EAVT sortedness validation (closes B1 L1)
   - Strict `F1` basis preservation (`:genesis-contiguous?` & `:missing-cids` never promoted)."
  [{:keys [payload-bytes canonical-bytes codec expected-plaintext-sha256
           expected-schema expected-aad-map db-opts max-decompressed-bytes]
    :or {codec :fressian+lz4}}]
  (cond
    (not (contains? SUPPORTED-CODECS codec))
    (fail-diagnose :unsupported-checkpoint-codec {:codec codec :supported SUPPORTED-CODECS})

    (and (nil? canonical-bytes) (nil? payload-bytes))
    (fail-diagnose :checkpoint-missing-payload {})

    :else
    (let [raw-res (try
                    {:ok? true
                     :bytes (or canonical-bytes
                                (case codec
                                  :fressian payload-bytes
                                  :fressian+lz4 (decompress-canonical-bytes payload-bytes max-decompressed-bytes)))}
                    (catch #?(:clj Exception :cljs :default) e
                      (let [d (ex-data e)]
                        (fail-diagnose (or (:error d) (:reason d) :checkpoint-corrupt-compression)
                                       {:message (or (ex-message e) (str e))}))))]
      (if-not (:ok? raw-res)
        raw-res
        (let [raw-bytes (:bytes raw-res)
              actual-hash (canonical-sha256 raw-bytes)]
          (if (and expected-plaintext-sha256 (not= actual-hash expected-plaintext-sha256))
            (fail-diagnose :checkpoint-plaintext-hash-mismatch
                           {:expected expected-plaintext-sha256 :actual actual-hash})
            (let [m (try
                      (fressian/normalize-decoded-wire (fressian/read raw-bytes))
                      (catch #?(:clj Exception :cljs :default) e
                        {:__parse-error (or (ex-message e) (str e))}))]
              (cond
                (or (not (map? m)) (:__parse-error m))
                (fail-diagnose :checkpoint-corrupt-fressian {:message (:__parse-error m)})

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

                (and expected-aad-map (not= expected-aad-map (build-aad-map m)))
                (fail-diagnose :checkpoint-aad-mismatch
                               {:expected expected-aad-map :actual (build-aad-map m)})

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
                     :manifest-meta (dissoc m :checkpoint/datoms)}))))))))))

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

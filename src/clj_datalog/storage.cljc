(ns clj-datalog.storage
  "Pure Sans-IO `.cljc` Minimal 3-Method Storage Port (`ILogStorage`),
   `InMemoryLogStorage` Adapter, and Core-Verified Genesis-Contiguous RFC 6962
   Basis Verification (`HIVE-BIP-002` §§1.3 & 3.3).

   Zero dependency on `bitecho` or `mealy`.")

(defprotocol ILogStorage
  "Minimal 3-method storage port decoupling `clj-datalog` from Bitecho/Hive."
  (get-blob-by-cid [this cid]
    "Returns `{:ok? true :cid cid :bytes bs}` (SHA-256 verified) or `{:ok? false :error ...}`.")
  (resolve-pointer [this subnet path]
    "Returns `{:ok? true :target-cid cid :seq n :authority hex :sig hex}` or `{:ok? false :error ...}`.")
  (read-log-range [this stream-id from-seq to-seq]
    "Returns `{:ok? true :entries [...] :from-seq n0 :to-seq n1 :complete-prefix? bool :merkle-root hex-or-nil}` or `{:ok? false :error ...}`."))

#?(:cljs
   (def ^:private sha256-k
     (js/Int32Array.
      #js [0x428a2f98 0x71374491 0xb5c0fbcf 0xe9b5dba5 0x3956c25b 0x59f111f1 0x923f82a4 0xab1c5ed5
           0xd807aa98 0x12835b01 0x243185be 0x550c7dc3 0x72be5d74 0x80deb1fe 0x9bdc06a7 0xc19bf174
           0xe49b69c1 0xefbe4786 0x0fc19dc6 0x240ca1cc 0x2de92c6f 0x4a7484aa 0x5cb0a9dc 0x76f988da
           0x983e5152 0xa831c66d 0xb00327c8 0xbf597fc7 0xc6e00bf3 0xd5a79147 0x06ca6351 0x14292967
           0x27b70a85 0x2e1b2138 0x4d2c6dfc 0x53380d13 0x650a7354 0x766a0abb 0x81c2c92e 0x92722c85
           0xa2bfe8a1 0xa81a664b 0xc24b8b70 0xc76c51a3 0xd192e819 0xd6990624 0xf40e3585 0x106aa070
           0x19a4c116 0x1e376c08 0x2748774c 0x34b0bcb5 0x391c0cb3 0x4ed8aa4a 0x5b9cca4f 0x682e6ff3
           0x748f82ee 0x78a5636f 0x84c87814 0x8cc70208 0x90befffa 0xa4506ceb 0xbef9a3f7 0xc67178f2])))

#?(:cljs
   (defn- rotr32
     [x n]
     (bit-or (unsigned-bit-shift-right x n) (bit-shift-left x (- 32 n)))))

#?(:cljs
   (defn- pure-js-sha256
     "Pure zero-dependency FIPS 180-4 SHA-256 for browser & Node CLJS (Axiom L9)."
     [^js u8]
     (let [len (.-byteLength u8)
           bit-len-hi (js/Math.floor (/ len 536870912))
           bit-len-lo (unsigned-bit-shift-right (* len 8) 0)
           padded-len (* 64 (js/Math.ceil (/ (+ len 9) 64)))
           padded (js/Uint8Array. padded-len)
           dv (js/DataView. (.-buffer padded))
           w (js/Int32Array. 64)]
       (.set padded u8 0)
       (aset padded len 0x80)
       (.setUint32 dv (- padded-len 8) bit-len-hi false)
       (.setUint32 dv (- padded-len 4) bit-len-lo false)
       (let [h (js/Int32Array. #js [0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a
                                    0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19])]
         (loop [off 0]
           (when (< off padded-len)
             (dotimes [i 16]
               (aset w i (.getInt32 dv (+ off (* i 4)) false)))
             (loop [i 16]
               (when (< i 64)
                 (let [w15 (aget w (- i 15))
                       w2 (aget w (- i 2))
                       s0 (bit-xor (rotr32 w15 7) (rotr32 w15 18) (unsigned-bit-shift-right w15 3))
                       s1 (bit-xor (rotr32 w2 17) (rotr32 w2 19) (unsigned-bit-shift-right w2 10))]
                   (aset w i (bit-or (+ (aget w (- i 16)) s0 (aget w (- i 7)) s1) 0))
                   (recur (inc i)))))
             (loop [i 0
                    a (aget h 0) b (aget h 1) c (aget h 2) d (aget h 3)
                    e (aget h 4) f (aget h 5) g (aget h 6) hh (aget h 7)]
               (if (< i 64)
                 (let [s1 (bit-xor (rotr32 e 6) (rotr32 e 11) (rotr32 e 25))
                       ch (bit-xor (bit-and e f) (bit-and (bit-not e) g))
                       temp1 (bit-or (+ hh s1 ch (aget sha256-k i) (aget w i)) 0)
                       s0 (bit-xor (rotr32 a 2) (rotr32 a 13) (rotr32 a 22))
                       maj (bit-xor (bit-and a b) (bit-and a c) (bit-and b c))
                       temp2 (bit-or (+ s0 maj) 0)]
                   (recur (inc i)
                          (bit-or (+ temp1 temp2) 0) a b c
                          (bit-or (+ d temp1) 0) e f g))
                 (do
                   (aset h 0 (bit-or (+ (aget h 0) a) 0))
                   (aset h 1 (bit-or (+ (aget h 1) b) 0))
                   (aset h 2 (bit-or (+ (aget h 2) c) 0))
                   (aset h 3 (bit-or (+ (aget h 3) d) 0))
                   (aset h 4 (bit-or (+ (aget h 4) e) 0))
                   (aset h 5 (bit-or (+ (aget h 5) f) 0))
                   (aset h 6 (bit-or (+ (aget h 6) g) 0))
                   (aset h 7 (bit-or (+ (aget h 7) hh) 0)))))
             (recur (+ off 64))))
         (let [out (js/Uint8Array. 32)
               out-dv (js/DataView. (.-buffer out))]
           (dotimes [i 8]
             (.setInt32 out-dv (* i 4) (aget h i) false))
           out)))))

(defn- sha256-bytes
  "Cross-platform SHA-256 returning raw 32-byte digest (`byte[]` on JVM, pure `Uint8Array` on CLJS)."
  [bs]
  #?(:clj
     (let [md (java.security.MessageDigest/getInstance "SHA-256")]
       (.digest md ^bytes bs))
     :cljs
     (pure-js-sha256 bs)))

(defn- bytes->hex
  [bs]
  #?(:clj
     (let [^bytes arr bs
           sb (StringBuilder. (* 2 (alength arr)))]
       (dotimes [i (alength arr)]
         (.append sb (format "%02x" (bit-and (int (aget arr i)) 0xFF))))
       (.toString sb))
     :cljs
     (let [n (.-byteLength bs)
           hex-chars "0123456789abcdef"]
       (loop [i 0
              acc ""]
         (if (< i n)
           (let [b (aget bs i)]
             (recur (inc i)
                    (str acc
                         (.charAt hex-chars (unsigned-bit-shift-right b 4))
                         (.charAt hex-chars (bit-and b 15)))))
           acc)))))

(defn sha256-hex
  "Cross-platform FIPS 180-4 SHA-256 returning lowercase 64-hex digest.
   Accepts a UTF-8 string or raw byte array (`byte[]` on JVM, `js/Uint8Array` on CLJS)."
  [input]
  (let [bs (if (string? input)
             #?(:clj (.getBytes ^String input java.nio.charset.StandardCharsets/UTF_8)
                :cljs (.encode (js/TextEncoder.) input))
             input)]
    (bytes->hex (sha256-bytes bs))))

(defn- concat-prefixed
  [prefix-byte & byte-chunks]
  #?(:clj
     (let [total (reduce + 1 (map #(alength ^bytes %) byte-chunks))
           out (byte-array total)]
       (aset-byte out 0 (unchecked-byte prefix-byte))
       (loop [off 1
              rem byte-chunks]
         (when (seq rem)
           (let [^bytes c (first rem)
                 n (alength c)]
             (System/arraycopy c 0 out off n)
             (recur (+ off n) (rest rem)))))
       out)
     :cljs
     (let [total (reduce + 1 (map #(.-byteLength %) byte-chunks))
           out (js/Uint8Array. total)]
       (aset out 0 prefix-byte)
       (loop [off 1
              rem byte-chunks]
         (when (seq rem)
           (let [c (first rem)
                 n (.-byteLength c)]
             (.set out c off)
             (recur (+ off n) (rest rem)))))
       out)))

(defn- str->utf8
  [^String s]
  #?(:clj (.getBytes s java.nio.charset.StandardCharsets/UTF_8)
     :cljs (.encode (js/TextEncoder.) s)))

(defn compute-rfc6962-root
  "Pure byte-level RFC 6962 binary Merkle tree root over an ordered sequence of leaf CID strings.
   Leaves hash `0x00 || UTF-8(cid)`; internal nodes hash `0x01 || left-32-bytes || right-32-bytes`."
  [leaf-cids]
  (if (empty? leaf-cids)
    (bytes->hex (sha256-bytes (str->utf8 "")))
    (let [hash-leaf (fn [cid] (sha256-bytes (concat-prefixed 0x00 (str->utf8 (str cid)))))
          hash-node (fn [l r] (sha256-bytes (concat-prefixed 0x01 l r)))
          largest-pow2-less-than (fn [n]
                                   (loop [p 1]
                                     (if (< (* 2 p) n)
                                       (recur (* 2 p))
                                       p)))]
      (letfn [(mth [leaves]
                (let [n (count leaves)]
                  (if (= n 1)
                    (hash-leaf (first leaves))
                    (let [k (largest-pow2-less-than n)]
                      (hash-node (mth (subvec leaves 0 k))
                                 (mth (subvec leaves k n)))))))]
        (bytes->hex (mth (vec leaf-cids)))))))

(defn make-in-memory-storage
  "Constructs a deterministic `ILogStorage` adapter backed by plain maps for tests."
  [{:keys [blobs pointers streams]}]
  (reify ILogStorage
    (get-blob-by-cid [_ cid]
      (if-let [b (get blobs cid)]
        {:ok? true :cid cid :bytes (:bytes b)}
        {:ok? false :error :not-found :cid cid}))

    (resolve-pointer [_ subnet path]
      (if-let [p (get pointers [subnet path])]
        (assoc p :ok? true)
        {:ok? false :error :pointer-not-found :subnet subnet :path path}))

    (read-log-range [_ stream-id from-seq to-seq]
      (if-let [entries (get streams stream-id)]
        (let [filtered (vec (filter (fn [e]
                                      (let [s (long (or (:seq e) 0))]
                                        (and (>= s (long from-seq))
                                             (<= s (long to-seq)))))
                                    entries))
              cids (mapv :cid filtered)]
          {:ok? true
           :entries filtered
           :from-seq (long from-seq)
           :to-seq (long to-seq)
           :complete-prefix? (<= (long from-seq) 1)
           :merkle-root (compute-rfc6962-root cids)})
        {:ok? false :error :stream-not-found :stream-id stream-id}))))

(defn verify-stream-basis
  "Core-verified genesis-contiguous basis check (`HIVE-BIP-002` §3.3).
   Adapter `:complete-prefix?` is treated strictly as a hint — core independently:
   1. Verifies entries are contiguous with zero gaps starting from genesis (`seq <= 1`).
   2. Recomputes the RFC 6962 Merkle root over returned entry CIDs.
   3. Verifies that root matches the signed pointer head `:target-cid` when genesis-contiguous.
   Fails closed with `:basis-verification-failed` on any root mismatch."
  [storage subnet path stream-id from-seq to-seq]
  (let [ptr (resolve-pointer storage subnet path)
        rng (read-log-range storage stream-id from-seq to-seq)]
    (cond
      (not (:ok? ptr))
      {:ok? false :error :basis-verification-failed :cause (:error ptr)}

      (not (:ok? rng))
      {:ok? false :error :basis-verification-failed :cause (:error rng)}

      :else
      (let [entries (vec (sort-by :seq (:entries rng)))
            seqs (mapv :seq entries)
            contiguous? (and (seq seqs)
                             (= seqs (vec (range (first seqs) (inc (last seqs))))))
            starts-at-genesis? (and (seq seqs) (<= (long (first seqs)) 1))
            genesis-contiguous? (boolean (and contiguous? starts-at-genesis?))
            recomputed-root (compute-rfc6962-root (mapv :cid entries))
            expected-root (:target-cid ptr)]
        (if (and genesis-contiguous? (not= recomputed-root expected-root))
          {:ok? false
           :error :basis-verification-failed
           :expected-root expected-root
           :recomputed-root recomputed-root}
          {:ok? true
           :stream-id stream-id
           :entries entries
           :seq-range (if (seq seqs) [(first seqs) (last seqs)] [0 0])
           :head-cid expected-root
           :genesis-contiguous? genesis-contiguous?
           :merkle-root recomputed-root
           :missing-cids []})))))

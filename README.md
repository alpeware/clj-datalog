# `alpeware/clj-datalog`

Zero-dependency, pure Sans-IO `.cljc` (JVM + Browser/Node ClojureScript) client-side Datalog engine (`HIVE-BIP-002`).

## Namespaces
- `clj-datalog.compare` — Canonical `±2^53` numeric projection & bit-identical 8-rank JVM/CLJS total comparator
- `clj-datalog.btree` — Pure persistent B-tree sorted set (branching factor 32) + O(N) bottom-up `from-sorted-vec` bulk-loader
- `clj-datalog.index` — Covering `EAVT` / `AEVT` / `AVET` indexes, LWW `:db.cardinality/one`, reserved `:bitecho/*` guard, byte/depth/blob caps
- `clj-datalog.storage` — Minimal 3-method `ILogStorage` protocol, `InMemoryLogStorage`, pure FIPS 180-4 SHA-256 (Browser & Node safe), RFC 6962 verifier
- `clj-datalog.query` — Selectivity-ordered join planner, closed built-in predicates, aggregates, `not`/`not-join`, `pull`, single-stream `as-of`/`since`, pure budgets & fail-closed partial-log guard
- `clj-datalog.rules` — Stratified recursive rules (`:in $ %`), Tarjan SCC negative-cycle guard, indexed semi-naive fixpoint evaluator
- `clj-datalog.checkpoint` — Canonical EDN checkpoint codec, strict `:checkpoint/version` guard, basis-preserving restore & delta-compatibility verifier
- `clj-datalog.shell` — Single-authority generation-tagged Sans-IO lifecycle reducer (`:shell/datalog`)

## Running Tests & CI
```bash
clojure -M:format
clojure -M:lint
clojure -M:test
clojure -M:test-cljs
```

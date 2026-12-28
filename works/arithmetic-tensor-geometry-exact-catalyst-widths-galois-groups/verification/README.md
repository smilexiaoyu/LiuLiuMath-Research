# P8 formal verification

Chunqing Liu and Chuyu Liu, *Exact Catalyst Widths for Galois Groups C_p × C_(p^a)* ([Hexagon 2612.10521v1](https://hexagonmath.org/2612.10521v1)).

**Accepted on 2026-12-28 (UTC):** all 205 source modules (179 newly compiled and 26 exact historical objects reused under identical source/dependency custody), and 934 actual Lean type/axiom-audited roots (903 named and 31 compiled anonymous instances). The audited scope includes the paper's original exact-width, equality/complement and explicit degree-nine width-21 results under the stated hypotheses. The axiom audit uses only the subsets of propext, Classical.choice and Quot.sound.

- [Frozen Lean source archive](lean-source.zip), SHA-256 `324352336b0dd7d0a6691c3343ec52298f13a8bf6250011c267cc7b195a4c4a6`. All 205 .lean files and the Apache-2.0 license are the accepted source bytes. Historical candidate-only comments are preserved to retain source identity; the linked evidence records their actual acceptance. [Import entry](ATGP8.lean) and [paper endpoints](PaperEndpoints.lean) are exact excerpts from that archive.
- [Dependency pins](dependencies.json), [topological build order](BUILD_ORDER.txt), [source/object identities](SOURCE-OBJECT-IDENTITY.json), [934 ordered roots](ROOTS-934.json), [native audit of all 934 types and axioms](AUDIT-934.json), [root bindings](ROOT-BINDINGS.json), [paper-to-theorem map](PAPER-LEAN-MAP.csv).
- [Verification details](verification-status.json) with binary, input and original exit/log hashes, peak resource observations, and exact source references for the two semantic supplements. The public report is a privacy-preserving factual projection; original machine receipts, raw signed supplement, private logs and the full proof export are retained separately.

## Same-export checking

All six checking routes exited 0 on the same immutable 389,117,116-byte, 45,724-declaration proof export (SHA-256 `96692625f96aef48ba4a13d17e89c078ebe624fe875d5f38deb2cb81c4fae775`, 934 original audited roots). The one-record negative export changes only the proof value of `ATG.P8.Nine.prime_307` to its proposition type (SHA-256 `2cba95ace9004f9507202ec3a07a0a73f540d7942e4b042718b8e759b3ba3888`).

| Route | Positive exit | Negative exit | Acceptance |
| --- | ---: | ---: | --- |
| leanchecker | 0 | 1 | Guarded PASS |
| leanchecker-paranoid | 0 | 1 | Guarded PASS |
| lean4lean | 0 | -6 | Signed exact-pair semantic rejection supplement; original outer FAIL retained |
| con-leche | 0 | 1 | Guarded PASS |
| con-ron | 0 | 1 | Guarded PASS |
| nanoda_bin | 0 | 101 | Signed exact-pair semantic rejection supplement; original outer FAIL retained |

The two supplemented negative runs are **not ordinary guarded PASS**. For lean4lean, the actual kernel rejection reached the error-formatting path and a secondary diagnostic environment failure caused SIGABRT. For nanoda, the pinned implementation failed at the definitional-equality assertion on the exact one-proof mutation. The independent source/diagnostic review and genuine owner signature establish these pair-specific rejections; they do not classify generic crashes as mathematical failures. The original outer FAIL states are unchanged and no checker was rerun for either supplement. Ordinary/paranoid share an implementation; con-leche/con-ron are related tools. This is six actual checking routes, not six wholly unrelated designs.

The independent final data-only verifier exited 0. Its retained original receipt SHA-256 is `2f1b19c900fe2db6157493155881fdf77359c862766bedde085d69a44e299cf2`; signed supplemental text SHA-256 `7be3950b3e80cce97997e4a904bebdaf340291dad4b5052ca2afe5ff4c516110` and signature SHA-256 `5a7b1c3ed40950782b67eace1c132ff529226915fec39bdb197cff6e9286dc76`. These hashes identify retained original evidence, not a claim that the redacted public summary is itself the signed object.

## Reproduction

1. Extract `lean-source.zip` without changing any source bytes. Verify the archive and per-module hashes in [SOURCE-OBJECT-IDENTITY.json](SOURCE-OBJECT-IDENTITY.json). Use the pinned Lean 4.37.0 toolchain and exact Git package revisions from [dependencies.json](dependencies.json). Use compatible dependency object trees in the listed order; project objects go in a separate writable isolated directory.
2. From the extracted source directory, recompile only the needed modules in [BUILD_ORDER.txt](BUILD_ORDER.txt) order (module-to-file mapping in the identity JSON). Historical production used `-j1 -M 5120 -DwarningAsError=true`, and emitted .olean/.ilean and module sidecars where applicable. For example, with a correctly prepared local provider set, use `lean --root="$source" -j1 -M 5120 -DwarningAsError=true -o "$obj/$rel.olean" -i "$obj/$rel.ilean" "$source/$rel.lean"`, where `$rel` is the module path without .lean, and `LEAN_PATH` lists the isolated object/source roots followed by the compatible provider libraries. Create output parent directories first. Exact historical compiler/output hashes are recorded for custody; a separate machine build can differ in object serialization.
3. Import `ATGP8` and audit the exact 934 names in ROOTS-934.json using `#check @decl` and `#print axioms decl`. The provided [ordinary negative controls](controls/) must each be rejected. The paper mapping preserves the earlier source-label mapping and separate historical statuses; its final acceptance column refers to the common frozen proof export.
4. Export the same ordered roots with a Lean4Export 3.1.0-compatible exporter; the actual original lower-memory exporter binary hash is recorded in dependencies.json. Check complete closure and original hypotheses; measure actual input hashes rather than presuming byte-identical reproduction. The actual six command shapes and pinned checker hashes are in verification-status.json. The two pair-specific supplement procedures are documented there; do not treat other signals/panics as successes.

No compiled objects, caches, toolchain binaries, raw 389 MB export, credentials, private logs or manuscript translations are distributed here. No new computation was run for this publication.

Lean code: Apache-2.0. Mathematical text: CC BY 4.0.

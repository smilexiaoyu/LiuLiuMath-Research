# ATG-P9 verified Lean formalization

Companion to *Compatible Lattices and Rectangular Amplifications of Integral Composition Tensors*, by Chunqing Liu and Chuyu Liu.

This bundle preserves the exact 87 Lean 4.37.0 source modules from the accepted build, including both ordinary audit modules. All 1,387 audited roots depend only on the standard Lean axioms (propext, Classical.choice, Quot.sound). The same complete exported project proof was accepted (actual exit 0) by Lean default, Lean paranoid, Lean4Lean, Nanoda, ConLeche, and ConRon.

The two audit modules also have separate actual audit tasks, whose sealed audit.json evidence and receipt hashes differ from their separately accepted six-facet build objects. Both task kinds bind identical source hashes. The validation artifact_sha256 for each audit module is that audit task's object seal, not the build .olean hash. Audit.json SHA-256: ATGP9.Audit 2df210eb32a2f64d41eb5683d82cd62ca8074def1ef60edae60c62641338352c; ATGP9.AuditSupplement 986e5b2205a23359bb53af6e218a0aed8d174d441ba540e53d407b23025f3c62. Both real audit task children exited 0.

The mutation test is isolated to Init: a single Nat.add_comm proof reference is replaced by its type reference. Four tools report conventional negative rejection. For Lean4Lean and Nanoda, exact prior mathematical type rejection and separate diagnostic behavior were verified through two signed supplements; original FAIL receipts remain preserved, and the full project positives were actually run and accepted. No generic crash or nonzero exit is treated as evidence of rejection.

See VALIDATION.json, AUDIT-ROOT-BINDINGS.json, and SOURCE-AND-ACCEPTANCE-MANIFEST.json for the precise recorded scope and SHA-256 evidence. SOURCE-MANIFEST.sha256 covers the source and evidence files. The large proof export and machine-local caches are excluded. Historical SOURCE ONLY comments in frozen Lean files are left byte-identical and describe the earlier preparation phase, not the current validation status. The native validation did not re-run an unscoped Lake build; the pinned Lake configuration is included for reproducibility. Source proof verification is distinct from independent comparison of every manuscript statement.

The Lean sources are licensed under Apache-2.0. The separately published manuscript retains its original license.

## Public source archive and reproduction

- [Complete frozen source and evidence archive](lean-source.zip) (SHA-256: `53bcf3da776356e7d74cd69a9b69465c636a306b0e88ecef281474656f628572`).
- [Validation details](VALIDATION.json), [audited root bindings](AUDIT-ROOT-BINDINGS.json), [source/object acceptance manifest](SOURCE-AND-ACCEPTANCE-MANIFEST.json), and [toolchain pins](TOOLCHAIN-PINS.json).

Extract the ZIP into a clean working directory and check all its payload hashes using `sha256sum -c SOURCE-MANIFEST.sha256` (or `shasum -a 256 -c SOURCE-MANIFEST.sha256`). With a compatible installed Lean 4.37.0 and the pinned Mathlib revision, the accompanying Lake configuration is provided for an independent `cd lean && lake build` reproduction. The recorded build used the native pinned compiler and dependency closure, not an unscoped Lake rebuild.

The published paper is [Hexagon 2612.10575v1](https://hexagonmath.org/2612.10575v1). The frozen project proof acceptance is reported separately from the manuscript; the paper PDF and original English-only TeX source have not changed.

# Native Lean formalization of Riemann–Roch for Finite Seam Graphs in Synthetic Arithmetic Cohomology

Authors: Chunqing Liu and Chuyu Liu. Paper: https://hexagonmath.org/2612.09483v1 (published preprint; dissemination does not establish independent peer review).

## What is verified

The native **Lean 4.34.1** mathematics release 068 is checked: 3,197 mathematical project receipts plus three verified shared upstream modules, 1,509 audited roots, only `Classical.choice`, `Quot.sound`, and `propext`. The frozen proof set includes upstream and support mathematics; it is not 3,200 new author results. 27 compiler warnings were recorded. A complete 3.06 GB common export of 249,099 declarations passed replay by the native default Lean kernel using a source adapter to the export interface, including all 1,509 roots. An actual one-field corrupt proof of `SACRR.Final.page111_realization` was correctly rejected on its type. See `VALIDATION.json` for digest-bound evidence. Full six-checker acceptance is pending; this native replay is not a claim of six standalone checker runs. The publisher's version 1 remains the paper-only deposit; the formalization is a separate author release.

The proof covers the stated finite-seam and spectral hypotheses, the existence of a genuine arithmetic system simultaneously for finite axis types and the actual triangle comparison, not arbitrary higher-dimensional topology or every possible realization. Principal entry points:
- `SACRR.Paper.riemann_roch_all_degrees` — finite-axis all-degrees statement.
- `SACRR.Paper.arithmetic_finite_axes` — a single ready screen gives original arithmetic systems, finite models, unit normalization, and the cycle-family/matching formula.
- `SACRR.Arithmetic.theorem_1_2` — arithmetic construction and comparison.
- `SACRR.Combinatorics.phi_by_cycle_families` — cycle-family expansion.
- `SACRR.Final.arithmetic_realization` — actual signed triangle pair, same local data and opposite Euler lengths.
- `SACRR.Final.page111_realization` — genuine zero-width effective triangle in a common sheaf, actual Euler length strictly below matching prediction 0 and determinant prediction 2(sqrt E)^3, and reversed-sign example of positive Euler length.

## Source archive and portability

This source-only distribution contains 3,200 Lean source files with pinned upstream and generated project dependencies. Exactly **3,171 files retain byte-for-byte native source identity**. The remaining 29 checked-term carriers differ only in the literal object-file path, from the native absolute build location to `../build/lib/lean/<provider>.olean` relative to the source working directory. Their proof-root lists, theorem statements, term checking code and imported mathematics are unchanged. `source-manifest.json` records original and distributed digests individually; `root-index.json` records the actual 1,509 audited types and axiom sets; the package build order includes both import and term-provider edges. The public relocated layout has been statically checked, not freshly compiled in that layout. The native accepted mathematics and full proof replay are the actual verified evidence.

The Python replay helper defaults to byte verification, and `--build` is explicit. See BUILD.md for prerequisites and reconstruction. No compiled objects, private logs, proprietary resource configuration, or multi-gigabyte proof export are included.

## License and provenance
The paper is CC BY 4.0; Lean source is Apache-2.0, with upstream notices retained. 2,879 files are pinned OpenAI/math sources (commit 5fb5af031f96140e0879663415a68e2969072960); 321 are project source modules (including support). See NOTICE.md and source-manifest.json. No endorsement by OpenAI is implied.

[Download the source-only release](lean-source-068.zip) (SHA-256: `104c01ef77937f4abec64d26b62751e8cc97cb6f5cf0451a99376e70449d9a74`, 9,720,854 bytes). The archive contains BUILD.md and the replay helper. [Validation summary](VALIDATION.json).

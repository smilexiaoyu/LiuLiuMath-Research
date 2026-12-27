# P12: formal proof and verification

Chunqing Liu and Chuyu Liu. Lean source is Apache-2.0; manuscript CC BY 4.0.

This directory provides the 87 checked Lean source modules (in [lean-source.zip](lean-source.zip)), version locks, build order, 270 audit roots and source-relative statement records. [SHA256SUMS](SHA256SUMS) identifies each archived item. Public archive excludes private machine paths, logs, credentials, compiled objects and shared dependencies. Extract the archive and use Lean 4.37.0 with the exact Mathlib revision named in the lock, in dependency order from build-plan.json. Audit entry: ATG.P12.Audit. The main mathematical roots include ATG.P12.quadratic_feas_iff, ATG.P12.principal_spectra_characterization and ATG.P12.fixed_format_principal_spectra.

The actual original verifier accepted 87/87 modules and audited 270/270 roots (211 theorems, 59 definitions). Six checking routes accepted the same proof export; leanchecker and leanchecker-paranoid share a code base. Dependency closure 42,321 declarations, only Classical.choice, Quot.sound and propext. The R3 manuscript was aligned with these checked proof routes; source, roots, locks and export were unchanged. The final author disclosure update changes no mathematics or Lean source. The old two-minimum argument is retained as separate auxiliary results; the general measure-space L1 identification is a classical cited input. Machine verification is not independent human peer review.

[Verification status](verification-status.json) · [Statement map](THEOREM-MAP.csv) · [API registry](API-REGISTRY.csv)

Published Hexagon [2612.09130v1](https://hexagonmath.org/2612.09130v1), 2026-12-27T07:53:17.225Z (UTC). All 12 official source files match the approved archive, and all 17 PDF page contents match apart from the added first-page publisher identifier.

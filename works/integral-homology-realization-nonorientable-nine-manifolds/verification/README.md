# Integral homology realizability in nonorientable manifolds — exact Lean 4.37 sources

Authors: Chunqing Liu and Chuyu Liu. Source license: Apache-2.0.

This archive contains the exact 1,474 project source files used by the native verified final dependency closure (1,443 historical qualified modules and 31 current service-verified modules). The cumulative historical project had 1,598 qualified modules; files outside the final dependency closure are not included. No verified source bytes have been modified. The 31 current modules have 222 audited theorem roots.

The two original endpoint declarations are `Papers.NonorientableNine.FinalRealizability.nine` and `Papers.NonorientableNine.FinalRealizability.sharp` in `Papers/NonorientableNine/FinalRealizability.lean`. Both passed the pinned native checker and ordinary axiom audit. The allowed axioms are `Classical.choice`, `Quot.sound` and `propext`.

The source manifest identifies each exact file and its historical or current custody; build order gives the exact full local import closure. The original immutable external manifest pins all 11 packages, including PaperLib, TauCeti and Mathlib. External source libraries and compiled caches are not included; 242 previously missing TauCeti objects were qualified from the pinned public upstream source and their exact source hashes are listed.

## Reproduction instructions (not re-executed during this release preparation)

Use Lean 4.37.0 and the included fixed `lean-toolchain`, `lake-manifest.json`, and source files. The `lakefile.toml` is a new standalone Lake configuration derived for this source-only archive; it pins the original PaperLib revision. Standard Lake commands for a separately provisioned compatible environment are:

```sh
lake build Papers.NonorientableNine.FinalRealizability
```

`BUILD-ORDER.json` lists all direct source imports in dependency order; `DEPENDENCIES.json` provides the exact original package revisions and native provider order. Do not substitute incompatible package versions. If an upstream cache lacks an object, rebuild it from its pinned public source. This publication package was not rebuilt; verified source identity and historical native artifacts are established by the recorded source and receipt digests, rather than a new reproduction run.

## Verification state

The same complete exported proof is 2,052,867,095 bytes and has SHA-256 `4edaaba3d25b991e40c3516e2ee2edb9343c9af7e195eaa26efa1cbe14c638ad`. The strict full structural closure and ordinary axiom checks passed. At the archive preparation timestamp, 3/6 execution routes had accepted the same exported proof (see `VERIFICATION.json`). Remaining route outcomes, including resource-guard stops or explicit user cancellation, are not mathematical rejections. A six-route completion is not claimed unless all six pass. The large export, private machine logs and signing material are intentionally excluded. The historical separate control checks are not represented as a full-project mutated negative replay.

## Public archive identity

[Exact Lean source archive](lean-source.zip), SHA-256 `17fb2345955b3546aa51b1a1de8471864bd36cbb4d8f97685ae2e0bfc6dd22dc`; 1,474 source modules and 222 ordinary audited roots in the 31 current modules. Original final endpoint source SHA-256 `9e3ec2aceea55ae9f90c4a192b53d66079d6c6bbfac3aee6631c61feef53a7ba`; full structural export SHA-256 `4edaaba3d25b991e40c3516e2ee2edb9343c9af7e195eaa26efa1cbe14c638ad`. See the archive for the exact proof types, frozen dependency lock, build order, custody and route receipts. The independently checked main endpoints correspond to Theorem A of the English manuscript. The paper includes a presentation of the ten-dimensional calculation different from the formal proof route; no line-by-line equivalence of every auxiliary paper proof is claimed.

## Subsequent checking status (2026-12-29 10:34:25 UTC)

Three of six independent checking routes remain accepted. The later Lean4Lean attempt terminated under resource protection (child exit −15, group peak about 28.61 GiB; receipt SHA-256 ad7f6382ee8fbec120bdf3100aa7e02a978188f25bde2085cb375ed3a3cf9cfa). This was not a mathematical rejection. The remaining routes are paused without verdict. The source ZIP and its dated verification snapshot are unchanged; both original native endpoints remain accepted.

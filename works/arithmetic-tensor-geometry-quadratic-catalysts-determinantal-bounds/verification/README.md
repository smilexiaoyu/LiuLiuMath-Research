# ATG-P7: verified Lean source and acceptance evidence

*Integral Classes of Quadratic Catalysts Attaining All Determinantal Bounds* — Chunqing Liu and Chuyu Liu, [Hexagon 2612.10620v1](https://hexagonmath.org/2612.10620v1). The published mathematical manuscript and its CC BY 4.0 license are unchanged.

[Download exact frozen Lean source and English evidence (ZIP)](lean-source.zip). The source is licensed under Apache-2.0. The authors authorized publication of the exact previously accepted archive on 2026-12-29. The archive retains its original pre-publication wording and bytes (including its preparation-only metadata) as historical evidence, rather than modifying a previously verified object.

## Accepted proof and scope

Lean 4.37.0 project accepted: 191 modules (including three auxiliaries), 4,836 audited roots and six complete positive checks on one immutable export; four direct strict negative rejections and two signed exact semantic rejection supplements. The published-paper fidelity review binds 95 mathematical labels and 10 structural headings to a map containing 315 actual checked declaration types; scope is the stated quadratic setting.

The archive contains all 191 accepted Lean sources (188 mathematical/project modules and three audit/export auxiliaries; 101 historical exact modules reused, 90 current verified modules), their individual SHA-256 values and ordered imports, 4,836 ordinary audited roots using only the three standard axioms, the full 315 actual checked-type bindings and the 105-label correspondence map, plus a separate English fidelity review. The 95 mathematical labels have actual audited declaration support. Ten labels describe manuscript structure. The result addresses the quadratic catalyst classification question posed in P0 §8 within the published splitting-denominator, coprimality, concentrated-valuation and positive-deficit hypotheses. In the specified Gaussian genus, 324 locally feasible classes have exactly four globally exact classes. This does not assert a general higher-degree classification.

## Six checking routes on one frozen export

The complete positive export contains 88,107 declarations in 728,365,186 bytes, SHA-256 `1a1db5ab7596ce841b82d3341eb5dc4e208416d759df5e97df1e7526f171ecfd`. The complete equal-length negative input changes only two bytes in the proof value of the audited root `ATG.P7.optimal_iff_factorization`, SHA-256 `019ba28bb5b7878845ca80f218ca8b23981d0b00f0a65448e7a95716fbb54f21`.

| Route | Positive exit | Negative exit | Original state | Acceptance |
|---|---:|---:|---|---|
| leanchecker | 0 | 1 | PASS | direct strict positive/negative |
| leanchecker-paranoid | 0 | 1 | PASS | direct strict positive/negative |
| lean4lean | 0 | -6 | FAIL | exact signed semantic rejection supplement |
| nanoda_bin | 0 | 101 | FAIL | exact signed semantic rejection supplement |
| con-leche | 0 | 1 | PASS | direct strict positive/negative |
| con-ron | 0 | 1 | PASS | direct strict positive/negative |

All six full positive runs actually exited zero. Lean4Lean's negative exit -6 and Nanoda's negative exit 101 remain recorded as original FAIL states: exact negative mathematical type rejection was independently established from the pinned checker source and original diagnostics, signed and verified as two supplements. No generic panic/signal acceptance and no checker rerun for these supplements. The archive records the raw evidence hashes and precise semantic justification. The two default/paranoid modes and structurally related checkers are different replay routes, not necessarily six independently designed kernel algorithms.

Actual final verification receipt SHA-256: `7b2d77ef5dd60eaac580c21e43f442e8a7e0de85537b9daf4c53a25ad3251b69` (2026-12-29 UTC).

## Exact package and reproduction

- ZIP: 1,202,188 bytes, 204 members (203 payload checksums); SHA-256 `2e99405b1d4aab9b2782242c64313123193538acb88bd2c763a98f8c776593fe`.
- `source-manifest.json` SHA-256: `0db22f30b65fa68fa5987599c20bb451ab68dfbc70d46f7302de7cbfc09dd78f`.
- `evidence-summary.json` SHA-256: `31e16bcbc80a3a5e658325ed985beb94731733ea2451e8a065bada11e66a4f0b`.
- `paper-label-map.json` SHA-256: `a9edc8b235f95825cb35dcd55b96d9d41229eac5b72cc1d80f3ab3634a848a3b`.
- `mapped-root-types.json` SHA-256: `b3ea1c2ec01033ad2a7ef5f91cca5663bf97e9fe24df0c976384d0fb6f11b9db`.

The frozen source was accepted with the pinned Lean 4.37.0 compiler, native direct Lean and recorded eight ordered provider roots; see the archive README, exact toolchain, dependency pins, source DAG and ordinary root order. Reproduce in dependency order against those pinned packages. The archive intentionally excludes generated compilation objects, private logs/keys and the full large NDJSON files. The exact original source retains seven historical mathematical documentation lines in Chinese in one Lean file to preserve verified hashes, as expressly authorized; the public manuscript, manuscript source and verification documentation are English.

The author manuscript PDF and TeX archive are independently preserved at `778cdd2a00de2d76e68f1171720a8d80ae9a60ff9167dc69fb5ba69fd0a00af2` and `9bfd8959de7fba9d2843b272d381cf03ae456bfced63d53e7707eaeb141831d3`; the publisher PDF and publisher source archive have their own frozen hashes `30cb9c4be8506e202b7182d0b7e5f1850ff4eb1a4f3a90afd8c7f10df9d49f2a` and `46ceec714ed51cc9ca1aa9f4108f07241388dab10a2c6d55fa62abaa5b6b6bc4`. The 11 English TeX member hashes agree across those distinct archives and the fidelity map.

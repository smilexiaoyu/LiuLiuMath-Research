# Common Recovery under Relabeling: Exact Cycle-Flow Duality and Rigid Stability Gaps

**Authors:** Chunqing Liu, Chuyu Liu.  
**Author repository preprint:** 2026-12-30 (UTC), 14 pages, CC BY 4.0.

## Mathematical result

We study common recovery of the value at the origin from normalized subset-average observations in two abelian groups, with a single coefficient vector and directions related by an arbitrary labeling map. A parity-weighted bipartite graph gives an exact criterion for recoverability, including determination by an arbitrary nonlinear rule. In the finite model the optimal stability constant is a minimum over signed circulations measured in the original observation coordinates, and an attained dual maximum. The observation-coordinate norm is essential: in a five-direction binary example the exact common cost is 7, whereas the least independently charged closed-walk ratio is 9. For each n≥2 we construct two relabelings of the same 6n+3 directions in a binary group. Both have recovery depth two, neither extends additively nor preserves a labeled triangle, and neither admits a reduction to fewer directions by mutually compatible additive maps. Their exact costs are 10n+3 and (10n+3)/(2n−1). The ratio 2n−1 is sharp in the specified marked class with costs above five. Thus stability can separate without changing either underlying observation system, even under these rigidity constraints.

## Scope

A parity-weighted bipartite graph characterizes common recovery under arbitrary relabeling; the minimum signed-circulation norm in observation coordinates equals an attained dual maximum. In a five-direction binary example the common cost is 7 while the independent edge-fare ratio is 9. For each n≥2, two rigid relabelings of the same 6n+3 directions, with common depth two, have exact costs 10n+3 and (10n+3)/(2n−1). Their ratio 2n−1 is sharp in the specified marked class with costs above five, not all configurations.

## Materials

- [English PDF](https://smilexiaoyu.github.io/LiuLiuMath-Research/research/common-recovery-relabeling-cycle-flow-duality/manuscript.pdf)
- [English-only TeX source (2 TeX files)](paper/source.zip)
- [Frozen Lean 4.37.0 source (73 files; Apache-2.0)](verification/lean-source.zip)
- [Verification and evidence scope](verification/README.md)
- [Research record and citation](https://smilexiaoyu.github.io/LiuLiuMath-Research/research/common-recovery-relabeling-cycle-flow-duality/)

Published in Hexagon as [2612.12135v1](https://hexagonmath.org/2612.12135v1) at 2026-12-30T09:23:10.311Z (UTC). [Permanent publication and citation page](https://smilexiaoyu.github.io/LiuLiuMath-Research/papers/2612.12135/). Both public English TeX files match the author archive byte for byte. Lean 4.37.0: 73 exact frozen source modules and 259 audited roots; six complete same-export positive checks, four direct strict negative rejections and two exact semantic negative-rejection supplements. Original diagnostic HOLDs preserved.

SHA-256:
- English PDF: c9412d656c7346123565d8c990a923332dfb69495e69ea6fb169ff13cd258298
- English TeX ZIP: 4bacbb733703a5a43a03405c7444765ffda93f3edd564928808d4ba86f7ccfd1
- Lean source ZIP: a0369912d75ef293cf07129636ec95ad22643681f961805cc9a38dd232fb3f64

Paper and TeX source: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source: [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

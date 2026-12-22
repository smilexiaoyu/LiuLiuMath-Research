# A Planar Counterexample to the Homological Pisot Substitution Conjecture

**Chunqing Liu and Chuyu Liu** · [中文](README.zh-CN.md)

Published preprint: [Hexagon 2612.06143v1](https://hexagonmath.org/2612.06143v1) · [PDF](https://hexagonmath.org/pdf/2612.06143v1).

## Manuscript and source

- [Author manuscript (PDF, 7 pages)](../../docs/research/higher-dimensional-pisot-79/manuscript-v1.pdf) · [pdfLaTeX source](paper/main.tex).
- [Complete frozen Lean 4.36.0 source and dependency locks](verification-bg3/lean-source.zip) · [inspect the final theorem](verification-bg3/BGOriginalConjectureThree.lean).
- [Publication checksums](release-sha256.txt) · [website](https://smilexiaoyu.github.io/LiuLiuMath-Research/research/higher-dimensional-pisot-79/).
- Paper and PDF: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The authors' Lean code is Apache-2.0; dependencies retain their respective licenses and attributions.

## Mathematical scope

A substitution on 24 marked rectangles has integral first Čech cohomology of rank four but not pure discrete translation spectrum. Every nonempty fibre of its geometric realization contains at least three tilings. Its scalar expansion is (9 + 4√5)I₂; the generalized degree is four. The ordinary integral group, rather than essential cohomology, is at issue. The rational and integral rank counterexamples and the geometric-realization fibre obstruction are separate conclusions (Akiyama et al., Conjecture 7.9; Barge–Gambaudo, Conjectures 5 and 3). The lower bound concerns whole fibres, does not assert an exact generic degree, and does not give a separate proof of Barge–Gambaudo's general Theorem 2.

## Verification

The rational-cohomology and translation-spectrum endpoint and its [historical verification sources](https://github.com/smilexiaoyu/LiuLiuMath-Research/tree/a21066dbd4168be2a9a9a30b53a22c22a229db5a/works/higher-dimensional-pisot-79/verification) remain available unchanged. The source archive adds 80 modules for the integral and geometric-realization conclusions, ending at `Pisot79BG.BargeGambaudo3.original_BG3_counterexample`. The final checked theorem uses only `propext`, `Classical.choice`, and `Quot.sound`. The archive distinguishes the recorded project runs from source-integrity replay; it does not claim a fresh rebuild of every dependency.

- Main theorem: `Pisot79.Native.original_rule_and_space_certificate`
  ([source](verification/src/OriginalEndpoints.lean#L34)).
- [Reproduction instructions](verification/README.md) and
  [frozen verification summary](verification/verification-summary.json).
  The recorded Lean 4.36.0 run on macOS arm64 freshly checked 72 project
  modules using already source-verified frozen dependencies. The main theorem
  uses only the three standard Lean axioms.
- The source lock describes the exact inputs, not a claim of a separately
  reproduced all-source build on other platforms. The package requires
  the pinned external Lake packages and the reference Lean/cache artifacts.
  All 873 project/vendor sources can be prepared offline from this snapshot.


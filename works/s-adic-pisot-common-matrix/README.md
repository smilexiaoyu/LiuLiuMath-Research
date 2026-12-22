# Geometric Conjugacy and Tilings for Common-Matrix S-adic Pisot Shifts

**Chunqing Liu and Chuyu Liu**

## Published preprint

[Hexagon 2612.06192v1](https://hexagonmath.org/2612.06192v1) · [Official PDF](https://hexagonmath.org/pdf/2612.06192v1) · [Citation record](https://smilexiaoyu.github.io/LiuLiuMath-Research/papers/2612.06192/). Published 2026-12-22 (UTC).

## English manuscript

[Nine-page PDF](paper/v1/manuscript.pdf) · [LaTeX](paper/v1/main.tex) · [pdfLaTeX ZIP](paper/v1/source.zip) · [Research page](https://smilexiaoyu.github.io/LiuLiuMath-Research/research/s-adic-pisot-common-matrix/). The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); the [fixed Lean sources](https://github.com/smilexiaoyu/price-s-adic-pisot/tree/464c51b1c25b05bbb07331b8f6670e20ea016559/Prism-Verification) are separately licensed under Apache-2.0.

## Result

Fix a primitive incidence matrix whose characteristic polynomial is irreducible and whose dominant eigenvalue is a Pisot number. For every directive with this matrix, the prefix map gives a measurable conjugacy of the one-sided and two-sided shifts to translation on an explicitly described compact group. The original prefix sets form a labelled lattice tiling of a mixed real and non-Archimedean space, and their Haar volumes are the letter frequencies. The non-Archimedean coordinate is a matrix completion with an explicit product decomposition over the rational primes dividing the determinant. Neither recurrence of the directive nor unimodularity is required.

## Verification and scope

The Lean 4.36.0 endpoint is `Prism.full`. Its conclusions concern the actual directive, the intrinsic mixed group and the labelled lattice tiling; pure discrete spectrum follows from measured conjugacy. The exact comparison to the original AMS semiconjugacy, the number-field transport and the classical stepped tiling or its subdivision are outside this nine-page paper. The older manuscript below has broader scope. The archived build and checker records are historical; they are not reported as a new verification run.

## Fixed evidence

- [Earlier, broader research manuscript](https://github.com/smilexiaoyu/price-s-adic-pisot/blob/464c51b1c25b05bbb07331b8f6670e20ea016559/Prism-Verification/paper/Prism-EN.pdf)
- [Lean source](https://github.com/smilexiaoyu/price-s-adic-pisot/blob/464c51b1c25b05bbb07331b8f6670e20ea016559/Prism-Verification/project/Adic/Full.lean)
- [Reproduction entry point](https://github.com/smilexiaoyu/price-s-adic-pisot/blob/464c51b1c25b05bbb07331b8f6670e20ea016559/Prism-Verification/README.md)
- [Research PR](https://github.com/smilexiaoyu/price-s-adic-pisot/pull/4)

Cite this work by its authors and the fixed source commit `464c51b1c25b05bbb07331b8f6670e20ea016559`. The public catalog links existing evidence; it does not relicense it or claim peer review or acceptance into PaperLib.

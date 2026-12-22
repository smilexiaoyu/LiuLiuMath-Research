# Pure Discrete Spectrum for Noncommuting S-adic Systems under Fixed-Block Contraction

**Chunqing Liu and Chuyu Liu**

## Published preprint

[Hexagon 2612.06188v1](https://hexagonmath.org/2612.06188v1) · [Official PDF](https://hexagonmath.org/pdf/2612.06188v1) · [Citation record](https://smilexiaoyu.github.io/LiuLiuMath-Research/papers/2612.06188/). Published 2026-12-22 (UTC).

## English manuscript

[Research page](https://smilexiaoyu.github.io/LiuLiuMath-Research/research/s-adic-pisot-noncommuting/), [six-page PDF](paper/v1/manuscript.pdf), [LaTeX](paper/v1/main.tex), [pdfLaTeX ZIP](paper/v1/source.zip). Paper: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Separate [fixed Lean 4.36.0 sources](https://github.com/smilexiaoyu/price-s-adic-pisot/tree/fb3cfc6c21cf450e79482daf455fe3bcfefa5234/Prism-Verification/noncommuting-finite/release): Apache-2.0.

## Result

For a finite family of nonsingular incidence matrices over an arbitrary finite alphabet of size at least two, assume that every ordered product P of one fixed block length is entrywise positive and that its second compound has induced 1-norm strictly smaller than the smallest column sum of P. The original two-sided shift is uniquely ergodic and has pure discrete spectrum under arbitrary switching and arbitrary image-word orders. Commutation and unimodularity are not required.

## Verification and scope

The Lean 4.36.0 result is `Sadic.finite_alphabet`, with Lean and Nanoda replay recorded. The proof does not give a geometric tiling or cover the nonuniform physical-word-length budget formulation. Earlier proved milestones are [bounded variable powers](https://github.com/smilexiaoyu/price-s-adic-pisot/pull/5), the [commuting-family theorem](https://github.com/smilexiaoyu/price-s-adic-pisot/pull/6), and the [binary noncommuting theorem](https://github.com/smilexiaoyu/price-s-adic-pisot/pull/7).

## Fixed evidence

- [Text or result description](https://github.com/smilexiaoyu/price-s-adic-pisot/blob/fb3cfc6c21cf450e79482daf455fe3bcfefa5234/Prism-Verification/noncommuting-finite/release/Proof-ZH.md)
- [Lean source](https://github.com/smilexiaoyu/price-s-adic-pisot/blob/fb3cfc6c21cf450e79482daf455fe3bcfefa5234/Prism-Verification/noncommuting-finite/release/Higher/Main.lean)
- [Reproduction entry point](https://github.com/smilexiaoyu/price-s-adic-pisot/blob/fb3cfc6c21cf450e79482daf455fe3bcfefa5234/Prism-Verification/noncommuting-finite/README.md)
- [Research PR](https://github.com/smilexiaoyu/price-s-adic-pisot/pull/8)

Cite this work by its authors and the fixed source commit `fb3cfc6c21cf450e79482daf455fe3bcfefa5234`. The public catalog links existing evidence; it does not relicense it or claim peer review or acceptance into PaperLib.

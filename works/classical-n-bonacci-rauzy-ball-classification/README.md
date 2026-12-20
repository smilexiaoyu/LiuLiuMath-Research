# Closed-Ball and Boundary-Sphere Classification of Classical n-bonacci Central Rauzy Tiles

**Chunqing Liu and Chuyu Liu** · [中文](README.zh-CN.md)

Let `K_n` be the original central Rauzy tile for the classical `n`-bonacci substitution, for `n ≥ 2`. Two classifications hold:

- `K_n` is homeomorphic to a closed (n−1)-ball exactly when `n = 2, 3, 4`.
- The ambient frontier `∂K_n` is homeomorphic to `S^(n−2)` exactly when `n = 2, 3, 4`.

For every `n ≥ 5`, two separated interior branches and the exterior accumulate at the same explicit boundary point. The written proof uses invariance of domain for the tile and natural Čech–Alexander duality for the boundary; neither uses local flatness. The theorem concerns this classical family, not every substitution on `n` letters.

- [Combined English paper (PDF)](paper/Classical-n-bonacci-Ball-and-Boundary.pdf) · [editable LaTeX](paper/Classical-n-bonacci-Ball-and-Boundary.tex)
- [Lean 4.36.0 boundary verification and source](verification-boundary/README.md) · [Lean 4.33.1 whole-tile verification](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/d04c216adda5a5bf38bbc433bff40c7dd28cc46b/works/classical-n-bonacci-rauzy-ball-classification/verification/README.md)
- [Checksums](SHA256SUMS) · [Licensing](LICENSE.md)

The two Lean endpoints use **different pinned toolchains**. The boundary formalization uses integral singular homology and Mayer–Vietoris. It verifies the global frontier classification and a separate local statement: for every `n ≥ 5`, some frontier point has neither a Euclidean chart nor a half-space chart in any finite dimension. The formal local statement is existential and is not claimed to identify the paper's displayed witness. The scope and exact formal declarations are given in the linked verification guide.

## Original closed-ball release

The prior closed-ball-only [PDF](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/d04c216adda5a5bf38bbc433bff40c7dd28cc46b/works/classical-n-bonacci-rauzy-ball-classification/paper/Closed-Ball-Classification.pdf) and [editable LaTeX](paper/Closed-Ball-Classification.tex), its [frozen Lean 4.33.1 source](verification/Lean-4.33.1-Source.tar.xz), and its [exact arithmetic replay](verification/replay.py) remain available unchanged. The arithmetic replay is over finite certificates; the uniform induction, not finite extrapolation, covers all higher orders.

The companion [Tetranacci](https://hexagonmath.org/2612.04493v1), [Pentanacci](https://hexagonmath.org/2612.04990v1), and [Hexanacci](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/675e29cf350d4069edfc7911c4c7d03bf5de25e1/works/hexanacci-rauzy-nonball/paper/Hexanacci-Boundary.pdf) papers are available separately.

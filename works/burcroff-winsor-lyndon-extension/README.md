# An Eventually Periodic Extension Theorem for Generalized Lyndon Words

**Chunqing Liu and Chuyu Liu** · [中文](README.zh-CN.md)

We prove Burcroff and Winsor's [extension conjecture](https://arxiv.org/pdf/1905.04746v2#page=13) for arbitrary alphabets and arbitrary position-dependent total orders. Every finite generalized Lyndon word of length at least two is the prefix of an infinite generalized Lyndon word for the same orders. The extension is eventually periodic: repeat the suffix beginning at a rotation cut with a longest common prefix. This preserves all original strict first discrepancies, and every positive shift reduces to one of those comparisons.

- [Hexagon preprint 2612.05310v1](https://hexagonmath.org/2612.05310v1)
- [English paper (PDF)](paper/Burcroff-Winsor-Extension-Theorem.pdf) · [Editable LaTeX](paper/main.tex)
- [Lean 4.36.0 source and verification scope](verification/README.md) · [Checksums](SHA256SUMS) · [Licenses](LICENSE.md)

The Lean endpoint is the original conjecture at a fixed PaperLib definition. The displayed period and uniform first-discrepancy bounds are justified in the paper and are not claimed as separately verified Lean declarations. This deposit is not an upstream PaperLib contribution or peer review.

# A near-critical complexity bound for smooth binary words

**Chunqing Liu and Chuyu Liu** · [中文](README.zh-CN.md)

Let p(n) count *all* smooth words of length n over {1,2}, and let ρ = log 3 / log(3/2). The [English paper](paper/smooth-word-complexity.pdf) proves

**p(n) = O(n^(ρ + 1.63 × 10⁻⁸)).**

Two complementary primitives grow to the same length but carry opposite discrepancies between the numbers of ones and twos. Averaging their next length updates cancels the first-order error. This turns a fixed letter-frequency tolerance into a quadratic exponent loss. [Cassaigne–Henry, v6, §5.1](https://arxiv.org/html/2603.10733v6#S5.SS1) gave ρ + 0.00023. The gain concerns the **excess in the exponent**, not the count itself.

The main bound uses Cassaigne–Henry's Proposition 5.1 for the full smooth language. A separate refinement gives ρ + 1.62 × 10⁻⁸ if one uses [Rao’s reported depth-33 cycle bound](https://www.arthy.org/kola/kola.php); that optimization is not rerun here. The sharp O(n^ρ) bound and the letter density of the initialized Kolakoski sequence are not claimed.

- [English short note](paper/smooth-word-complexity.pdf) · [LaTeX source](paper/smooth-word-complexity.tex)
- [Verification and its exact scope](verification/README.md): selected combinatorial identities and rational gates have been checked in Lean 4.36.0. The complete asymptotic theorem has **not** been formally verified.
- [Licenses](LICENSE.md) · [file checksums](SHA256SUMS)

To rebuild the note, run `pdflatex -no-shell-escape -halt-on-error smooth-word-complexity.tex` twice in `paper/`.

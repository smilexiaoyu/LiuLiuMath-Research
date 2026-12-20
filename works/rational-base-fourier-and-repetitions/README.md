# Fourier Cancellation, Pattern Frequencies, and Repetitions in Rational Bases

[中文](README.zh-CN.md) · [Research catalog](../../README.md)

**Chunqing Liu and Chuyu Liu**

[Hexagon preprint 2612.04597v1](https://hexagonmath.org/2612.04597v1)

For the digit sum $s(n)$ of a nonnegative integer in a coprime rational base $p/q$, $p>q\ge2$, this paper proves:

- **Uniform Fourier cancellation (Theorem 1.1).** If $\omega^{p-q}\ne1$, the sum of $\omega^{s(n)}e^{2\pi i\theta n}$ over an interval of length $L$ is $O_{p,q}(L^{1-c_{p,q}|1-\omega^{p-q}|^2})$, uniformly in the starting point and real frequency $\theta$. The excluded case is an exact additive-character resonance.
- **Digit-sum and pattern laws (Corollary 4.1 and Theorem 5.1).** On fixed progressions the law has one exact congruence obstruction. At arbitrary fixed offsets, joint digit-sum residues have computable rational frequencies given by a finite absorbing carry process, with a power-saving error uniform in the starting point.
- **An independent repetition theorem (Theorem 7.1).** In both conventions for the base-$3/2$ Thue–Morse word the critical exponent is $5$, including fractional repetitions. The unnormalized word contains $(101)^5$ at zero-based position $18$. This proves Shallit's conjecture as stated in Dekking's journal paper (Conjecture 10), using the nine-position difference structure of Cassaigne, Espinoza, Rigo and Stipulanti. The manuscript separately explains what their earlier results already imply about Dekking's Conjectures 7–9.

[English paper (PDF)](paper/rational-base-fourier.pdf) · [LaTeX source](paper/rational-base-fourier.tex) · [BibTeX](paper/references.bib)

**Status:** Lean 4.36.0 proofs are available for Theorem 1.1, Corollary 4.1, Theorem 5.1 (including its dynamical conclusion), and Theorem 7.1. See the [paper-to-Lean map and replay instructions](verification/README.md). The paper makes no claim about prime or square inputs.

To rebuild from the `paper/` directory, run `pdflatex rational-base-fourier.tex`, `bibtex rational-base-fourier`, then run the same `pdflatex` command twice.

The paper PDF and original LaTeX manuscript source are licensed under [CC BY 4.0](paper/LICENSE). The original Lean and replay code are licensed under [Apache-2.0](verification/LICENSE). Third-party material retains its applicable terms.

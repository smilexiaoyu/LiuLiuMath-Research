# Transcendence of Periodic-Directive Arnoux–Rauzy Words over Algebraic Bases

**Chunqing Liu and Chuyu Liu** · [中文](README.zh-CN.md)

[Hexagon preprint 2612.05330v1](https://hexagonmath.org/2612.05330v1) ·
[Read the submission edition (PDF)](paper/hexagon/Periodic-AR-Hexagon.pdf) ·
[pdfLaTeX ZIP and checksums](paper/hexagon/README.md) ·
[Frozen manuscript](paper/Periodic-AR-Transcendence-Revised.pdf) ·
[Lean verification](verification/) · [Paper-to-Lean correspondence](Paper-to-Lean.md)

## Theorem

Let the finite alphabet have at least two letters. For a periodic directive
whose period contains every letter, form its Arnoux–Rauzy limit word. For
every nonconstant integer coding, including noninjective codings, and every
complex algebraic base of modulus greater than one, the coded digit series
converges absolutely and has a transcendental value.

The witnesses in the proof may depend on the chosen base. The theorem does
not assert uniform strong echoing or cover arbitrary nonperiodic directives.

The submission edition changes editorial matter and references only. Theorem 1.1
and the proof sections are unchanged; the original proof identity remains fixed.
The new edition is not a new Lean replay.

## Verification and citation

Theorem 1.1 corresponds to
[`Papers.periodic_ar_algebraic_transcendence.periodic_ar_transcendence`](verification/Papers/periodic_ar_algebraic_transcendence/Main.lean).
The frozen Lean 4.36.0 proof was checked by Lean's kernel and independently
replayed by Nanoda. Its transitive axiom closure contains only `propext`,
`Classical.choice` and `Quot.sound`. The 45 Lean source files, toolchain, and
dependency/build configuration in this release are byte-for-byte identical
to the verified baseline; the packaging check is not a new kernel replay.
See [reproduction notes](verification/VERIFICATION.md) and [file checksums](SHA256SUMS).
This is a preprint, not a claim of peer review or acceptance into PaperLib.

To cite: Chunqing Liu and Chuyu Liu, *Transcendence of Periodic-Directive
Arnoux–Rauzy Words over Algebraic Bases*, preprint v1.0 (2026).
Use the full commit permalink in the catalog to identify this version.

Manuscript: [CC BY 4.0](paper/LICENSE.md). Lean sources:
[Apache-2.0](verification/LICENSE).

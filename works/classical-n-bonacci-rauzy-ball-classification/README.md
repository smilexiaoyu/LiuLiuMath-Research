# The Closed-Ball Property of Central Rauzy Tiles for Classical n-bonacci Substitutions: A Complete Classification

**Chunqing Liu and Chuyu Liu**

The original central Rauzy tile for the classical n-bonacci substitution is homeomorphic to a closed (n−1)-ball if and only if n is 2, 3, or 4. For each n≥5 the proof identifies a point with no local (n−1)-manifold chart, even with boundary. This does not classify the tiles' boundaries or claim that the number of letters determines ballness for arbitrary substitutions.

* [English paper (PDF)](paper/Closed-Ball-Classification.pdf) · [editable LaTeX](paper/Closed-Ball-Classification.tex)
* [Frozen Lean 4.33.1 source archive](verification/Lean-4.33.1-Source.tar.xz) · [main Lean declaration](verification/AllOrders.lean)
* [Verification instructions](verification/README.md) · [exact arithmetic replay](verification/replay.py) · [checksums](SHA256SUMS) · [licensing](LICENSE.md)

For n=5–9 the proof uses finite exact address-graph certificates. For n≥10 there is a uniform description of candidate addresses. The base orders are 10–16. For n≥17, the proof sends any additional reaching pair to a distinct additional pair one order lower. This is not extrapolation from a finite range of values of n. The independent Python replay covers the finite arithmetic; the archived Lean endpoint is the full classification.

The separate [Tetranacci](../tetranacci-rauzy-closed-three-ball/README.md), [Pentanacci](../pentanacci-rauzy-nonball/README.md), and [Hexanacci](../hexanacci-rauzy-nonball/README.md) entries are retained as stand-alone results.

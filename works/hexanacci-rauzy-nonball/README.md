# The Hexanacci Rauzy tile is not a closed five-ball

**Chunqing Liu and Chuyu Liu**

Consider the classical substitution 1 → 12, 2 → 13, 3 → 14, 4 → 15,
5 → 16, 6 → 1. For its original central Rauzy tile, the point
P(−6453, −3253, −1638, −828, −418, −213)/5 is on the boundary. Each
sufficiently small open neighborhood of the point has disconnected
intersection with the tile's interior. No subset of the tile containing
a relative neighborhood of the point is homeomorphic to a closed
five-ball. In particular the whole tile is not a closed five-ball.

This is a stand-alone specialization, with an explicit local conclusion.
It does not characterize other substitutions or assert anything about
global connectedness or whether the boundary is a four-sphere.

- [English short note (PDF)](paper/Hexanacci-Nonball.pdf)
- [Editable LaTeX manuscript](paper/Hexanacci-Nonball.tex)
- [Lean 4.36.0 and independent integer replay](verification/README.md)
- [Framework and third-party source provenance](verification/SOURCE-PROVENANCE.md)
- [Licensing](LICENSE.md)

The manuscript can be rebuilt from its directory with two runs of
`xelatex -no-shell-escape -halt-on-error Hexanacci-Nonball.tex`.
Check file integrity from this directory with `shasum -a 256 -c SHA256SUMS`.

See also the [complete closed-ball classification for classical n-bonacci central Rauzy tiles](../classical-n-bonacci-rauzy-ball-classification/README.md). This stand-alone result retains its own scope and toolchain.

# The Pentanacci Rauzy tile is not a closed four-ball

**Chunqing Liu and Chuyu Liu**

[Hexagon preprint 2612.04990v1](https://hexagonmath.org/2612.04990v1)

For the classical substitution 1 → 12, 2 → 13, 3 → 14, 4 → 15, 5 → 1,
we give an explicit boundary point of the **original central Rauzy tile**
where every sufficiently small ambient open neighborhood has disconnected
intersection with the tile's interior. No subset containing a relative
neighborhood of this point is homeomorphic to a closed four-ball.
In particular the whole tile is not homeomorphic to a closed four-ball.

The conclusion concerns this substitution, not all five-letter
substitutions. It does not assert that the tile itself is disconnected
or that its boundary is not a three-sphere.

- [English three-page note (PDF)](paper/Pentanacci-Rauzy-Nonball.pdf) · [LaTeX source](paper/main.tex)
- [Lean 4.36.0 and exact arithmetic replay](verification/README.md)
- [Citing this work](CITATION.cff)

The work includes the English PDF and its source. No compiled Lean objects are included. To typeset the note, use the commands
below with XeLaTeX and the standard Latin Modern fonts (as distributed
by TeX Live). Do not run the compiler with shell escape enabled.

```sh
cd paper
xelatex -no-shell-escape -halt-on-error main.tex
xelatex -no-shell-escape -halt-on-error main.tex
```

See the verification README for toolchain installation and a project
rebuild from source, or use the arithmetic replay without installing Lean.
To check release-file integrity from this directory, run
`shasum -a 256 -c SHA256SUMS`.

See the [license overview](LICENSE.md) and [third-party sources and notices](verification/RauzyNonball/TopologyVendor/SOURCES.txt)
for the retained MIT and Apache-2.0 components.

See also the [complete closed-ball classification for classical n-bonacci central Rauzy tiles](../classical-n-bonacci-rauzy-ball-classification/README.md). This stand-alone result retains its own scope and toolchain.

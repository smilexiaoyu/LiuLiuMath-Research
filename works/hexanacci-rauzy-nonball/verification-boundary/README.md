# Lean 4.36.0 verification of the Hexanacci boundary

- [Source-only reproducibility archive](Hexanacci-Boundary-Lean436-Source.zip) · [Axiom audit](AXIOM-AUDIT.txt) · [Checksums](SHA256SUMS)
- [Hexanacci boundary paper](../paper/Hexanacci-Boundary.pdf) · [LaTeX](../paper/Hexanacci-Boundary.tex)
- [Original fixed Hexanacci non-ball verification package](https://github.com/smilexiaoyu/LiuLiuMath-Research/tree/6bb189ad1cb8c2ddc6da0f213b1cf10a94a161cb/works/hexanacci-rauzy-nonball/verification)

The archive preserves the actual source dependency closure (including third-party
notices) for two Lean declarations in its `source/HexanacciBoundary.lean`:

| Result | Declaration |
| --- | --- |
| The ambient frontier of the original `standardFixedTile 6` is not homeomorphic to the unit four-sphere in Euclidean five-space. | `HexanacciBoundary.frontier_not_four_sphere` |
| The same frontier has at least one point without a four-dimensional Euclidean chart. | `HexanacciBoundary.frontier_has_point_with_no_four_chart` |

Both statements were checked in a fresh endpoint module with pinned prebuilt
dependencies and use only `propext`, `Classical.choice`, and `Quot.sound`.
This does not assert a complete cold rebuild of Mathlib, or that Lean identifies
the point in the second declaration with the explicit point in the paper.
The paper proves that more specific local statement via Čech–Alexander duality;
the formal boundary route uses integral singular homology and Mayer–Vietoris.

To rebuild the archived sources, unpack the archive and follow its README:
install pinned Lean 4.36.0, obtain the pinned Mathlib cache, then run the
serial `rebuild.py`. The source manifest records every project source
hash, the dependency pins and build flags. The verification directory from
the original release is not overwritten. First-party source retains Apache-2.0;
vendored components retain the notices and licences bundled with the archive.

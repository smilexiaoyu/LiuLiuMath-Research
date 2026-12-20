# Classical \(n\)-bonacci ambient-boundary classification: Lean 4.36.0

[Source-only reproducibility archive](Classical-n-bonacci-Boundary-Lean436-Source.zip) · [Axiom audit](AXIOM-AUDIT.txt) · [Source provenance](SOURCE-PROVENANCE.md) · [Manuscript](../paper/Classical-n-bonacci-Ball-and-Boundary.pdf) · [Checksums](../SHA256SUMS)


## Exact scope

For every \(n\ge2\), the ambient frontier of the original central
`RauzyNonball.standardFixedTile n` (the projected fixed-word prefix
closure) is homeomorphic to the unit sphere in \(\mathbb R^{n-1}\)
precisely for \(n=2,3,4\). This is the formal statement that the frontier
is homeomorphic to \(S^{n-2}\) exactly at those orders.

| Result | Lean declaration |
|---|---|
| Complete classification, stated as a three-element list | `BonacciBoundary.fixedTile_frontier_sphere_iff_orders` in `source/BonacciBoundary/Classification.lean` |
| Equivalent classification with \(n\le4\) | `BonacciBoundary.fixedTile_frontier_sphere_iff` in the same module |
| An actual frontier point without any finite-dimensional Euclidean or half-space atlas on an open neighborhood, for \(n\ge5\) | `BonacciBoundary.fixedTile_no_euclidean_or_boundary_atlas` in `source/BonacciBoundary/StandardAtlas.lean` |

The positive Lean branch identifies the interval frontier, the three-letter
six-arc Jordan curve, and the four-letter boundary by gluing two sides to
hemispheres. It acts on the actual ambient coordinates. The negative branch
uses the uniform original-tile MarkedCut and integral singular homology
with Mayer–Vietoris. The paper uses a separate two-sided invariance-of-domain
argument for the positive boundary and a Čech–Alexander argument for the
negative boundary, so this is not claimed to be a line-by-line replay.

The independent **whole-tile closed-ball classification** is distributed
in its separately locked Lean 4.33.1 archive:
[fixed public source and verification guide](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/0110ca5d99b4a55197ba8a1ba9f89798265b3b20/works/classical-n-bonacci-rauzy-ball-classification/verification/README.md).
Its archive SHA-256 is
`259f5501cfde228d5ff9ace24026260c3cf78945daaaa0c7d3f71d5012d201d7`
and its endpoint is `LiuClassification.liu_n_bonacci_closed_ball_iff`.
We do not claim a single build of both classification endpoints.

## Reproduce the boundary source build

Install Lean `leanprover/lean4:v4.36.0` with elan. Unpack in an isolated,
writable directory. In the archive root, run `lake update` and
`lake exe cache get` to obtain the pinned external package sources
and cache. Then run:

```sh
python3 rebuild.py --packages .lake/packages --out ./replay-build
```

The script rejects changed or unpinned package checkouts, validates the
1,707 dependency-ordered project source SHA-256 entries, and verifies the
endpoint axiom output. Compilation is serial with a Lean limit of 2560 MiB.
The source-only archive does not bundle dependency build outputs or
download fallback assets. A full source build may take substantial time.
The included audit records successful historic proof checking and a fresh
byte-level source/receipt comparison; it is not a new cold rebuild.

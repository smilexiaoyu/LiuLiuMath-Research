# Source ownership and provenance

Original mathematics and release text: Chunqing Liu and Chuyu Liu.
These all-order ambient-boundary endpoints use the compiled generated `BonacciBoundary` module sources. This archive bundles their exact reachable Lean 4.36.0 sources, not an entire research workspace. The original fixed-word tile and arithmetic certificates are
defined in the existing `LiuClassification` and `RauzyNonball` trees;
the public order-six frozen release remains unchanged.

First-party source and replay code retain the Apache-2.0 terms of the
research code. Vendored files retain their original notices and terms.
The accompanying licence tree is not replaced by the first-party grant.

- `RauzyNonball/TopologyVendor`: retain the MIT Brouwer/Sperner work of
  harfe, revision 93a3eed3364281a9dbf9652bb52356a8db65057c, and Apache-2.0
  invariance-of-domain material of Steven Sivek and Kai Lam from
  mccorvie/classification-of-surfaces e3c7230fe78d7b056a415d9ecae6f77887046b32.
  See `licenses/RauzyNonball/TopologyVendor`.
- `DifferentialGeometry`: retains credits and original terms of
  qinz1yang/differential-geometry and contributors, historical revision
  7a48598d35109aa99d1cc678e2724c213cdf4ff3. The 4.36 port retains exact
  source headers and the applicable source-map and modification notices.
- `DifferentialGeometry/External/CanonicalTopology`: Ayush Khaitan
  and contributors; adaptation from plby/HopfProblem
  9ac8a456b526527837d7082ff775213ca8bc9809 where indicated. Original terms,
  nested Apache-2.0 notice and source map accompany the code.
- Other vendored subtrees included by the dependency closure retain their
  corresponding source maps, notices and per-file credit annotations in
  `licenses`. No vendored licence is changed by this release.

Mathlib and other runtime packages are pinned and are not redistributed.
The separately distributed manuscript and its TeX retain CC BY 4.0.

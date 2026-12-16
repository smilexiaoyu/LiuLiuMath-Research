# Third-party attribution

- **DifferentialGeometry.** The vendored subset under
  [vendor/differential-geometry](../vendor/differential-geometry) is from
  [qinz1yang/differential-geometry at 7a48598d35109aa99d1cc678e2724c213cdf4ff3](https://github.com/qinz1yang/differential-geometry/tree/7a48598d35109aa99d1cc678e2724c213cdf4ff3).
  The upstream [license](../vendor/differential-geometry/LICENSE) and
  [NOTICE](../vendor/differential-geometry/NOTICE) are preserved. Nested upstream
  work includes CanonicalTopology and HopfProblem, ClassificationOfSurfaces,
  Schoenflies, TauCeti, DeGiorgi, and RiemannMapping. See the respective nested
  license and modification records.
- **Bundled adaptations.** `RauzyN4/PinnedLoopCertified.lean` integrates selected
  portions of 431 Apache-2.0 upstream source files from that same
  DifferentialGeometry revision. It combines source into a separate Lean
  module, remaps imports, adjusts the scopes and selected private names, and
  adds the closed-loop verification declarations. The
  [upstream source list](pinned-loop-source-sha256.json) identifies the exact
  inputs. This file is a modified work, not a verbatim upstream file.
  Other DifferentialGeometry adaptations in `RauzyN4/` retain their individual
  authorship and source attribution.
- **ClassificationOfSurfaces.** The adapted sources under `N4SurfacePort/`
  preserve the copyright of the
  [ClassificationOfSurfaces contributors](https://github.com/mccorvie/classification-of-surfaces)
  and, where noted, Steven Sivek and Kai Lam. They use local import paths,
  verification options, and thin re-exports of the vendored geometric modules.
  The [license](../N4SurfacePort/ClassificationOfSurfaces/LICENSE) is included.
- **Hatcher algebraic topology.** The two `RauzyN4/WedgePort` modules named in
  the table below adapt
  [Deicyde/hatcher-at at 45fc63c5753603e2b72db4cf1b8658d618ef6a93](https://github.com/Deicyde/hatcher-at/tree/45fc63c5753603e2b72db4cf1b8658d618ef6a93).
  The project's [Apache-2.0 text](../LICENSES/Apache-2.0.txt) is retained.
  The latter module also credits the original Mathlib contribution,
  [Mathlib PR #28246](https://github.com/leanprover-community/mathlib4/pull/28246).

| Adapted module | Upstream source and authorship | Changes |
| --- | --- | --- |
| `WedgePortTopologyStrongDeformationRetract` | `Hatcher/Topology/StrongDeformationRetract.lean`, Jack McCarthy | Local elaboration options and explicit noncomputability |
| `WedgePortSphereLoopInOpenCover` | `Hatcher/Sphere/LoopInOpenCover.lean`, Sebastian Kumar | Local elaboration options and a noncomputable section |

Mathlib and its Lake dependencies are not redistributed as compiled files.
Their revisions are fixed by [lake-manifest.json](../lake-manifest.json).


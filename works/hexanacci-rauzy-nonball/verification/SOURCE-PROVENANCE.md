# Source provenance

The 58-module closure contains a reusable strip-geometry and arithmetic
framework. The files listed below under **Unchanged framework modules** retain
the Apache-2.0 license from the authors' earlier Pentanacci package
(copyright 2026 Chunqing Liu and Chuyu Liu), at this fixed revision:

https://github.com/smilexiaoyu/LiuLiuMath-Research/tree/d40cf00f27ae9ac300891d3858efe9542f906cf1/works/pentanacci-rauzy-nonball/verification

See the retained Apache-2.0 text in [LICENSE-framework](LICENSE-framework).
The verification helper scripts also reuse that framework; the local changes
adapt the project label and check the six-letter declarations and exact graph.
The existing Apache-2.0 notices on the earlier code are retained. This notice
does not license new contributions where a separate grant is needed.

The files under `RauzyNonball/TopologyVendor/` instead retain their own
MIT or Apache-2.0 licenses and upstream notices. See the per-file
[SOURCES.txt](RauzyNonball/TopologyVendor/SOURCES.txt).

## Modified framework modules

- `RauzyNonball/LowSourcesComplete.lean`: adapted the source bridge to the order-six certificate.
- `RauzyNonball/LowSourcesOriginal.lean`: adapted the source bridge to the order-six certificate.

In `Hexanacci.lean`, the geometric assembly reuses the local-cut framework
of the prior Pentanacci notes; the witness, exact address lasso and carry
computations are different order-six data. The finite modules
`SourcesLow6.lean` and `LowSourcesCase6.lean` specialize the accepted
all-orders source to order six and its current toolchain.

## Unchanged framework modules

- `RauzyNonball/Arithmetic.lean`
- `RauzyNonball/ArithmeticLinear.lean`
- `RauzyNonball/Dimension.lean`
- `RauzyNonball/Geometry.lean`
- `RauzyNonball/GeometryCellTiling.lean`
- `RauzyNonball/GeometryColumns.lean`
- `RauzyNonball/GeometryCoordinates.lean`
- `RauzyNonball/GeometryCubical.lean`
- `RauzyNonball/GeometryFacetDimension.lean`
- `RauzyNonball/GeometryGridWalk.lean`
- `RauzyNonball/GeometryGroups.lean`
- `RauzyNonball/GeometryIncidence.lean`
- `RauzyNonball/GeometryMeasure.lean`
- `RauzyNonball/GeometryParent.lean`
- `RauzyNonball/GeometryPaths.lean`
- `RauzyNonball/GeometryPerron.lean`
- `RauzyNonball/GeometryProjection.lean`
- `RauzyNonball/GeometryRegular.lean`
- `RauzyNonball/GeometryStrip.lean`
- `RauzyNonball/GeometrySurface.lean`
- `RauzyNonball/GeometryTiles.lean`
- `RauzyNonball/GeometryTiling.lean`
- `RauzyNonball/LowSourcesBounds.lean`
- `RauzyNonball/LowSourcesCertificates.lean`
- `RauzyNonball/LowSourcesFIR.lean`
- `RauzyNonball/LowSourcesModel.lean`
- `RauzyNonball/LowSourcesOrbit.lean`
- `RauzyNonball/LowSourcesPath.lean`
- `RauzyNonball/LowSourcesPhysical.lean`
- `RauzyNonball/LowSourcesWindow.lean`
- `RauzyNonball/Model.lean`
- `RauzyNonball/ModelCoding.lean`
- `RauzyNonball/ModelConvergence.lean`
- `RauzyNonball/ModelCylinders.lean`
- `RauzyNonball/ModelDeterminant.lean`
- `RauzyNonball/ModelDynamics.lean`
- `RauzyNonball/ModelFixedWord.lean`
- `RauzyNonball/ModelMarkov.lean`
- `RauzyNonball/ModelOriginalTile.lean`
- `RauzyNonball/ModelSubstitution.lean`
- `RauzyNonball/ResidualBounds.lean`
- `RauzyNonball/SourcesGraphs.lean`
- `RauzyNonball/SourcesLow.lean`
- `RauzyNonball/SourcesWords.lean`
- `RauzyNonball/Topology.lean`
- `RauzyNonball/TopologyCoordinates.lean`
- `RauzyNonball/TopologyIncidence.lean`

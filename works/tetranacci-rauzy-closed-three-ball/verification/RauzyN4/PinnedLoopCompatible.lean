import Lean.Replay
import RauzyN4.GeneratorCoreCertified
import RauzyN4.FrozenRelativeSurfaceGoal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Constructions
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import DifferentialGeometry.Topology.FundamentalGroup.Circle
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import DifferentialGeometry.Analysis.Calculus.Compactness.Superposition
import DifferentialGeometry.Topology.Homology.Algebra.FiniteType
import Mathlib.Algebra.Homology.QuasiIso
import DifferentialGeometry.Topology.Homology.FieldPathCones
import DifferentialGeometry.Topology.Homology.SmallChains.Union
import DifferentialGeometry.Topology.Homology.EulerCharacteristic
import DifferentialGeometry.Topology.Homology.Algebra.Biproduct
import DifferentialGeometry.Topology.Homotopy.DeformationRetract
import Mathlib.Topology.Homotopy.Path
import DifferentialGeometry.Topology.LoopSpace.Rotation
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
import DifferentialGeometry.Topology.PiecewiseLinear.Subdivision
import DifferentialGeometry.Topology.PiecewiseLinear.CellComplex
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
import DifferentialGeometry.Topology.PiecewiseLinear.ConePairExtension
import DifferentialGeometry.Topology.PiecewiseLinear.StdSimplexCone
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexAvoiding
import DifferentialGeometry.Topology.PiecewiseLinear.Gluing
import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.Prism
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphTopology
import DifferentialGeometry.Topology.Connected.ClosedCover
import DifferentialGeometry.Topology.PiecewiseLinear.EulerPolyhedra
import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
import DifferentialGeometry.Topology.SimplicialComplex.BoundaryCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
import Mathlib.Analysis.Convex.Caratheodory
import DifferentialGeometry.Topology.PiecewiseLinear.ChartGlue
import DifferentialGeometry.Topology.PiecewiseLinear.PLMap
import DifferentialGeometry.Topology.PiecewiseLinear.CircleAnnulusOrientation
import DifferentialGeometry.Topology.PiecewiseLinear.PieceRestrict
import DifferentialGeometry.Topology.PiecewiseLinear.VertexChart
import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Module.LocallyConvex
import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodManifold
import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
import DifferentialGeometry.Topology.PiecewiseLinear.GeneratedSubcomplex
import DifferentialGeometry.Topology.PiecewiseLinear.DualCells
import DifferentialGeometry.Topology.PiecewiseLinear.Triangulation
import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPolytope
import DifferentialGeometry.Topology.PiecewiseLinear.CylinderEndMap
import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
import DifferentialGeometry.Topology.PiecewiseLinear.Product
import DifferentialGeometry.Topology.PiecewiseLinear.CylinderCut
import DifferentialGeometry.Topology.PiecewiseLinear.PrismBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexNhdsWithin
import DifferentialGeometry.Topology.LoopSpace.CircleLiftOrientation
import DifferentialGeometry.Topology.PiecewiseLinear.Derived
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialMap
import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCells
import DifferentialGeometry.Topology.PiecewiseLinear.StarSubdivision
import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellCone
import DifferentialGeometry.Topology.PiecewiseLinear.StarIntersection
import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhood
import DifferentialGeometry.Topology.Homology.BettiNumber
import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRetraction
import DifferentialGeometry.Topology.PiecewiseLinear.SingularGeneralPosition
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import DifferentialGeometry.Topology.PiecewiseLinear.Cone
import DifferentialGeometry.Topology.PiecewiseLinear.LinkDimension
import DifferentialGeometry.Topology.PiecewiseLinear.MoiseChain
import DifferentialGeometry.Topology.PiecewiseLinear.RelativeDerived
import DifferentialGeometry.Topology.PiecewiseLinear.OneManifoldClassification
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexCoordinates
import DifferentialGeometry.Topology.PiecewiseLinear.Star
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.Instances.Sphere
import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
import DifferentialGeometry.Topology.PiecewiseLinear.CircleIntersection
import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscutExtension
import DifferentialGeometry.Topology.PiecewiseLinear.SphereDisk
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement
import DifferentialGeometry.Topology.PiecewiseLinear.CrosscutExtension
import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscut
import DifferentialGeometry.Topology.PiecewiseLinear.PlanarDiskUnion
import DifferentialGeometry.Topology.PiecewiseLinear.Groupoid
import DifferentialGeometry.Topology.PiecewiseLinear.PiecewiseAffineSimplicial
import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedra
import DifferentialGeometry.Topology.PiecewiseLinear.StarComplex
import Mathlib.Topology.UnitInterval
import DifferentialGeometry.Topology.PiecewiseLinear.ControlledInwardPush
import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFinitePLPastingManifold
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorph
import Mathlib.Geometry.Manifold.LocalInvariantProperties
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.ConeComplex
import DifferentialGeometry.Topology.PiecewiseLinear.IntervalHomeomorph
import DifferentialGeometry.Topology.LoopSpace.HomeomorphismOrientation
import DifferentialGeometry.Topology.PiecewiseLinear.Pasting
import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryBall
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies
import DifferentialGeometry.External.Schoenflies.BoundaryContinuity2
import DifferentialGeometry.External.Schoenflies.MatchedArc
import DifferentialGeometry.Topology.PiecewiseLinear.ComplexUnion
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.CapDeletion
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldFaces
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronLocalConnectedness
import DifferentialGeometry.Topology.Connected.TwoSided
import DifferentialGeometry.Topology.PiecewiseLinear.OrientationParity
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexComplex
import DifferentialGeometry.Topology.PiecewiseLinear.LocallyPolyhedral
import DifferentialGeometry.Topology.PiecewiseLinear.BallChain
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDerivedNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSpanningTrees
import DifferentialGeometry.Topology.PiecewiseLinear.SeparatingSurface
import DifferentialGeometry.Topology.PiecewiseLinear.ConnectedNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.FreeLoopFilling
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import DifferentialGeometry.Topology.PiecewiseLinear.PlanarSchoenflies
import DifferentialGeometry.Topology.PiecewiseLinear.PrismSphere
import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcPair
import DifferentialGeometry.Topology.PiecewiseLinear.RelativeSimplexTriangulation
import DifferentialGeometry.Topology.SimplicialComplex.MaximalFace
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import DifferentialGeometry.Topology.PiecewiseLinear.AffineImageTransport
import DifferentialGeometry.Topology.PiecewiseLinear.FaceLink
import DifferentialGeometry.Topology.PiecewiseLinear.LinkSubdivision
import DifferentialGeometry.Topology.PiecewiseLinear.Combinatorial
import DifferentialGeometry.Topology.PiecewiseLinear.ExhaustionGeneral
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubdivision
import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece
import DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialSolidTorus
import DifferentialGeometry.Topology.PiecewiseLinear.PLSchoenflies
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComplement
import DifferentialGeometry.Topology.ClosedBall.AnnulusImage
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import DifferentialGeometry.Topology.Homotopy.ConvexProduct
import DifferentialGeometry.Topology.PiecewiseLinear.Mesh
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceComponentClosure
import DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex
import DifferentialGeometry.Topology.PiecewiseLinear.Bicollar
import DifferentialGeometry.Topology.BicollarNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryHomology
import DifferentialGeometry.Topology.PiecewiseLinear.BettiPolyhedra
import DifferentialGeometry.Topology.PiecewiseLinear.OrderedChainCoordinates
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSphereRecognition
import Mathlib.Algebra.Field.ZMod
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskPair
import DifferentialGeometry.Topology.PiecewiseLinear.SphereCut
import DifferentialGeometry.Topology.PiecewiseLinear.RegionCellPush
import DifferentialGeometry.Topology.PiecewiseLinear.BicollarEmbedding
import DifferentialGeometry.Topology.ClosedBallImage
import DifferentialGeometry.Topology.Simplex.NormedBall
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphGluing
import DifferentialGeometry.Topology.PiecewiseLinear.PrismDisk
import DifferentialGeometry.Topology.PiecewiseLinear.SphereSchoenflies
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskExtension
import DifferentialGeometry.Topology.PiecewiseLinear.ArcSubset
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryInvariance
import DifferentialGeometry.Topology.PiecewiseLinear.DualCellDecomposition
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitDerivedCellBase
import DifferentialGeometry.Topology.PiecewiseLinear.FreeTriangleNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.FreeFaceTransport
import DifferentialGeometry.Topology.PiecewiseLinear.PlanarDiskSubdivision
import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcComplement
import DifferentialGeometry.Topology.PiecewiseLinear.CurveInclusion
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplementLink
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryComplement
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import DifferentialGeometry.Topology.SimplicialComplex.GeometricLink
import DifferentialGeometry.Topology.SimplicialComplex.GeometricRealizationHomeomorphism
import DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation
import DifferentialGeometry.Topology.VanKampen.TorsionFreeCover
import DifferentialGeometry.Topology.FundamentalGroup.Retraction
import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnectedComponents
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Defs.Induced
import DifferentialGeometry.Topology.VanKampen.BoundaryCollarOrientation
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.BasedCircle
import DifferentialGeometry.Topology.Homology.PathHomotopy
import DifferentialGeometry.Topology.Homology.Relative.Excision
import DifferentialGeometry.Topology.Homology.SmallChains.QuasiIso
import Mathlib.Analysis.Normed.Module.Basic
import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.BallMarkedExtension
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryMonotonicity
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphOpen
import DifferentialGeometry.Topology.PiecewiseLinear.Manifold
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBall
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialImage
import DifferentialGeometry.Topology.PiecewiseLinear.CollarGluing
import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalDiagram
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LemmaThree
import DifferentialGeometry.Topology.SimplicialComplex.EdgeGraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import DifferentialGeometry.Topology.PiecewiseLinear.PieceMap
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryGluing
import DifferentialGeometry.Topology.Connected.Dense
import DifferentialGeometry.Topology.PiecewiseLinear.BallInterior
import DifferentialGeometry.Topology.PiecewiseLinear.BallIntersectionBoundary
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy
import DifferentialGeometry.Topology.LoopSpace.BasedNaturality
import DifferentialGeometry.Topology.PiecewiseLinear.SolidTorus
import Mathlib.Analysis.Convex.PathConnected
import DifferentialGeometry.Topology.PiecewiseLinear.Exhaustion
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldConnectivity
import Mathlib.Topology.Algebra.Module.PerfectSpace
import DifferentialGeometry.Topology.Connected.Separation
import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralSeparation
import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed
import DifferentialGeometry.Topology.Connected.BoundaryReplacement
import DifferentialGeometry.Topology.PiecewiseLinear.EuclideanSurfaceOrientation
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceFilling
import DifferentialGeometry.Topology.SimplicialComplex.EulerCharacteristic
import Mathlib.Data.Nat.Choose.Sum
import DifferentialGeometry.Topology.SimplicialComplex.GeometricCompactness
import DifferentialGeometry.Topology.FundamentalGroup.OpenCoverKernel
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import DifferentialGeometry.Topology.LocalDegree.SphereCover
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexPush
import DifferentialGeometry.Topology.PiecewiseLinear.PiecewiseAffine
import DifferentialGeometry.Topology.PiecewiseLinear.OpenStar
import DifferentialGeometry.Topology.VanKampen.Based
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Piecewise
import DifferentialGeometry.Topology.PiecewiseLinear.ConvexCone
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDiskPush
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryInwardPush
import DifferentialGeometry.Topology.PiecewiseLinear.FiniteGluing
import DifferentialGeometry.Topology.PiecewiseLinear.MobiusSquare
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexAffine
import DifferentialGeometry.Topology.PiecewiseLinear.PieceInclusion
import DifferentialGeometry.Topology.PiecewiseLinear.EulerUnion
import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodRestriction
import DifferentialGeometry.Topology.PiecewiseLinear.Barycentric
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusEuler
import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusComponents
import DifferentialGeometry.Topology.PiecewiseLinear.DiskCapping
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyClasses
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.List.FinRange
import DifferentialGeometry.Topology.PiecewiseLinear.FaceStarBoundary
import DifferentialGeometry.Topology.SimplicialComplex.GeometricConnectivity
import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnected
import Mathlib.Geometry.Manifold.Instances.Real
import DifferentialGeometry.Topology.PiecewiseLinear.CircleParametrization
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldNeighborhood
import DifferentialGeometry.Topology.SimplicialComplex.EdgeConnectivity
import DifferentialGeometry.Topology.Connected.PhragmenBrouwer
import DifferentialGeometry.Topology.PiecewiseLinear.CircleAnnulusIsotopy
import DifferentialGeometry.Topology.PiecewiseLinear.PieceTransition
import DifferentialGeometry.Topology.PiecewiseLinear.StdChart
import DifferentialGeometry.Topology.PiecewiseLinear.DiskFilling
import DifferentialGeometry.Topology.PiecewiseLinear.PrismFrontier
import DifferentialGeometry.Topology.PiecewiseLinear.CollarSectorPolyhedron
import DifferentialGeometry.Topology.PiecewiseLinear.PrismDiskPair
import DifferentialGeometry.Topology.PiecewiseLinear.SphereGluing
import DifferentialGeometry.Topology.LoopSpace.InjectiveLoop
import DifferentialGeometry.Topology.SimplicialComplex.GeometricEulerCharacteristic
import DifferentialGeometry.Topology.Connected.BicollarComplement
import DifferentialGeometry.Topology.PiecewiseLinear.MapApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.LinkEuclidean
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryFaces
import DifferentialGeometry.Topology.PiecewiseLinear.OneManifoldComponents
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplement
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalCircleBicollar
import DifferentialGeometry.Topology.SimplicialComplex.ConnectedSpace
import DifferentialGeometry.Topology.Connected.BicollarSeparation
import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy
import DifferentialGeometry.Topology.PiecewiseLinear.ComplementComponents
import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexBallGluing
import DifferentialGeometry.Topology.Connected.ComponentNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryOfBall
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundaryImage
import DifferentialGeometry.Topology.PiecewiseLinear.ConeBaseFlat
import DifferentialGeometry.Topology.PiecewiseLinear.DiskPseudoIsotopy
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryFacets
import DifferentialGeometry.Topology.PiecewiseLinear.CirclePartition
import DifferentialGeometry.Topology.PiecewiseLinear.InnermostLevel
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalCycles
import DifferentialGeometry.Topology.PiecewiseLinear.PieceParametrization
import Mathlib.Tactic.Group
import DifferentialGeometry.Topology.PlanarJordan.CompactRegion
import DifferentialGeometry.Topology.PiecewiseLinear.BicollarManifold
import DifferentialGeometry.Topology.PiecewiseLinear.Section34Frame
import Mathlib.Topology.Order.Compact
import DifferentialGeometry.Topology.PiecewiseLinear.CompactEmbeddingApproximation
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import DifferentialGeometry.Topology.PiecewiseLinear.Homogeneity
import DifferentialGeometry.Topology.PiecewiseLinear.BallHomotopy
import DifferentialGeometry.Topology.PiecewiseLinear.IsomorphicSubdivision
import DifferentialGeometry.Topology.PiecewiseLinear.BallSphereLink
import DifferentialGeometry.Topology.PiecewiseLinear.HeightSubdivision
import Mathlib.Topology.Algebra.Module.FiniteDimension
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryExtension
import DifferentialGeometry.Topology.PiecewiseLinear.BallComplement
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryTraceTransport
import DifferentialGeometry.Topology.PiecewiseLinear.CurvePrism
import DifferentialGeometry.Topology.PiecewiseLinear.LinkSection
import Mathlib.Topology.Subpath

/-! Kernel-checked compatibility with the exact original n4 parent objects.

The standalone PinnedLoopCertified object has already been compiled from the
frozen source bundle. It is read as declaration metadata here, not imported.
Existing original-parent names are retained. Every remaining safe declaration
is checked again by Lean's official Environment.replay kernel interface in
that original environment. No axiom, unsafe declaration, partial declaration,
or new quotient primitive is accepted from the metadata input.

This transfers mathematical constants only. It does not claim equivalence of
the original module's instances, simplifier extensions, syntax or executable
code. The independently frozen original-object consumer remains mandatory.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let forbidden : Array Name := #[
    `DifferentialGeometry.Topology.Attachment.Basic,
    `DifferentialGeometry.Topology.Attachment.Defs,
    `DifferentialGeometry.Topology.Cell.Coordinates,
    `DifferentialGeometry.Topology.Connected.CollaredCover,
    `DifferentialGeometry.Topology.Connected.FiniteCover,
    `DifferentialGeometry.Topology.Covering.BoolCocycle,
    `DifferentialGeometry.Topology.Covering.CyclicSections,
    `DifferentialGeometry.Topology.Covering.CyclicSheetLabels,
    `DifferentialGeometry.Topology.Covering.DoubleCoverComponents,
    `DifferentialGeometry.Topology.Covering.EmbeddedProjection,
    `DifferentialGeometry.Topology.Covering.PLBoundary,
    `DifferentialGeometry.Topology.Covering.PLBoundaryLift,
    `DifferentialGeometry.Topology.Covering.PLMapLift,
    `DifferentialGeometry.Topology.Covering.PLNeighborhoodLift,
    `DifferentialGeometry.Topology.Covering.PLTriangulation,
    `DifferentialGeometry.Topology.Covering.Section,
    `DifferentialGeometry.Topology.Covering.SectionSplit,
    `DifferentialGeometry.Topology.Covering.Separation,
    `DifferentialGeometry.Topology.Covering.SheetTrace,
    `DifferentialGeometry.Topology.Covering.Sheets,
    `DifferentialGeometry.Topology.Covering.SimplyConnectedCover,
    `DifferentialGeometry.Topology.Covering.TwoSheetComponents,
    `DifferentialGeometry.Topology.Covering.TwoSheetSection,
    `DifferentialGeometry.Topology.FiberBundle.FiniteClosed,
    `DifferentialGeometry.Topology.FundamentalGroup.CircleLoopGenerator,
    `DifferentialGeometry.Topology.FundamentalGroup.CollaredClosedCover,
    `DifferentialGeometry.Topology.FundamentalGroup.LoopPower,
    `DifferentialGeometry.Topology.FundamentalGroup.Torus,
    `DifferentialGeometry.Topology.Homeomorph.Conjugate,
    `DifferentialGeometry.Topology.Homology.Algebra.FiniteTypeMap,
    `DifferentialGeometry.Topology.Homology.FieldCycles,
    `DifferentialGeometry.Topology.Homology.FieldHurewiczOne,
    `DifferentialGeometry.Topology.Homology.FundamentalGroupRank,
    `DifferentialGeometry.Topology.Homology.Local.Chart,
    `DifferentialGeometry.Topology.Homology.Local.Euclidean,
    `DifferentialGeometry.Topology.Homology.Local.HalfSpace,
    `DifferentialGeometry.Topology.Homology.Local.Manifold,
    `DifferentialGeometry.Topology.Homology.Local.Neighborhood,
    `DifferentialGeometry.Topology.Homology.OpenCover,
    `DifferentialGeometry.Topology.Homology.SmallChains.FiniteType,
    `DifferentialGeometry.Topology.Homology.SphereEuler,
    `DifferentialGeometry.Topology.Homotopy.ClosedCell,
    `DifferentialGeometry.Topology.Homotopy.DeformationRetractLoopPower,
    `DifferentialGeometry.Topology.Homotopy.DeformationRetractPath,
    `DifferentialGeometry.Topology.LoopSpace.CircleDegree,
    `DifferentialGeometry.Topology.LoopSpace.InjectivePathReparam,
    `DifferentialGeometry.Topology.Manifold.InteriorChart,
    `DifferentialGeometry.Topology.PiecewiseLinear.AdmissibleVertexMapVocabulary,
    `DifferentialGeometry.Topology.PiecewiseLinear.AmbientPolygonOrientation,
    `DifferentialGeometry.Topology.PiecewiseLinear.AnnulusCapping,
    `DifferentialGeometry.Topology.PiecewiseLinear.AnnulusComplement,
    `DifferentialGeometry.Topology.PiecewiseLinear.AnnulusCylinder,
    `DifferentialGeometry.Topology.PiecewiseLinear.ArcCapParameters,
    `DifferentialGeometry.Topology.PiecewiseLinear.ArcStraightening,
    `DifferentialGeometry.Topology.PiecewiseLinear.ArcStraighteningEnds,
    `DifferentialGeometry.Topology.PiecewiseLinear.ArcStraighteningFinal,
    `DifferentialGeometry.Topology.PiecewiseLinear.ArcStraighteningJunction,
    `DifferentialGeometry.Topology.PiecewiseLinear.ArcStraighteningStep,
    `DifferentialGeometry.Topology.PiecewiseLinear.ArrangementGeneralPosition,
    `DifferentialGeometry.Topology.PiecewiseLinear.ArrangementGeneralPositionDimension,
    `DifferentialGeometry.Topology.PiecewiseLinear.BallPair,
    `DifferentialGeometry.Topology.PiecewiseLinear.BallPairArc,
    `DifferentialGeometry.Topology.PiecewiseLinear.BallPairModel,
    `DifferentialGeometry.Topology.PiecewiseLinear.BallPairSimplex,
    `DifferentialGeometry.Topology.PiecewiseLinear.BicollarDiskPair,
    `DifferentialGeometry.Topology.PiecewiseLinear.BlockCoordinateAlgebra,
    `DifferentialGeometry.Topology.PiecewiseLinear.BoundaryAdaptation,
    `DifferentialGeometry.Topology.PiecewiseLinear.BoundaryCrossingBlock,
    `DifferentialGeometry.Topology.PiecewiseLinear.BoundaryCrossingChart,
    `DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDouble,
    `DifferentialGeometry.Topology.PiecewiseLinear.BoundaryEuler,
    `DifferentialGeometry.Topology.PiecewiseLinear.BoundaryLocalEmbedding,
    `DifferentialGeometry.Topology.PiecewiseLinear.BoundaryNeighborhoodRealization,
    `DifferentialGeometry.Topology.PiecewiseLinear.BoundaryWordFourArcs,
    `DifferentialGeometry.Topology.PiecewiseLinear.BranchBoundaryCollar,
    `DifferentialGeometry.Topology.PiecewiseLinear.BranchBoundarySweep,
    `DifferentialGeometry.Topology.PiecewiseLinear.BranchSeparation,
    `DifferentialGeometry.Topology.PiecewiseLinear.BranchSeparationBoundary,
    `DifferentialGeometry.Topology.PiecewiseLinear.BranchSignChain,
    `DifferentialGeometry.Topology.PiecewiseLinear.BranchSlideConjugation,
    `DifferentialGeometry.Topology.PiecewiseLinear.BranchSlideEndpoint,
    `DifferentialGeometry.Topology.PiecewiseLinear.BranchSlideSeparation,
    `DifferentialGeometry.Topology.PiecewiseLinear.CellMapTriangulation,
    `DifferentialGeometry.Topology.PiecewiseLinear.ChartConjugate,
    `DifferentialGeometry.Topology.PiecewiseLinear.ChartPolyhedron,
    `DifferentialGeometry.Topology.PiecewiseLinear.ChartSlideLong,
    `DifferentialGeometry.Topology.PiecewiseLinear.ChartTransitionRealisation,
    `DifferentialGeometry.Topology.PiecewiseLinear.CircleComponentClosure,
    `DifferentialGeometry.Topology.PiecewiseLinear.CircleFourPoints,
    `DifferentialGeometry.Topology.PiecewiseLinear.CirclePrismComparison,
    `DifferentialGeometry.Topology.PiecewiseLinear.CircleReflection,
    `DifferentialGeometry.Topology.PiecewiseLinear.ClosedBranchOrientability,
    `DifferentialGeometry.Topology.PiecewiseLinear.CocycleMonodromy,
    `DifferentialGeometry.Topology.PiecewiseLinear.CocycleWalkLift,
    `DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialPiece,
    `DifferentialGeometry.Topology.PiecewiseLinear.CommonWallComplex,
    `DifferentialGeometry.Topology.PiecewiseLinear.ConeSphereBoundary,
    `DifferentialGeometry.Topology.PiecewiseLinear.ConicalGermExtension,
    `DifferentialGeometry.Topology.PiecewiseLinear.ContractiblePolygonOrientation,
    `DifferentialGeometry.Topology.PiecewiseLinear.CoveringLift,
    `DifferentialGeometry.Topology.PiecewiseLinear.CoveringOrientation,
    `DifferentialGeometry.Topology.PiecewiseLinear.CoveringTriangulation,
    `DifferentialGeometry.Topology.PiecewiseLinear.CrossHalfPlaneCharts,
    `DifferentialGeometry.Topology.PiecewiseLinear.CrossHalfPlaneRectangle,
    `DifferentialGeometry.Topology.PiecewiseLinear.CrossHalfPlaneSeparation,
    `DifferentialGeometry.Topology.PiecewiseLinear.CrossHalfSpaceNormalForm,
    `DifferentialGeometry.Topology.PiecewiseLinear.CrossQuarterLink,
    `DifferentialGeometry.Topology.PiecewiseLinear.CutOutPieceOfClosureSubset,
    `DifferentialGeometry.Topology.PiecewiseLinear.CylinderSplice,
    `DifferentialGeometry.Topology.PiecewiseLinear.CylindricalBoundary,
    `DifferentialGeometry.Topology.PiecewiseLinear.CylindricalMonodromy,
    `DifferentialGeometry.Topology.PiecewiseLinear.CylindricalProduct,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedCapTrace,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedCarrier,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellCapNeighbors,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellCore,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellCover,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellSubcomplex,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellSurfaceTrace,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedCrossingArcs,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedIntervalLink,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodHomology,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodLoop,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodPolygon,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedSurfaceArc,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedSurfaceArcsAndCaps,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedSurfaceBoundaryFaces,
    `DifferentialGeometry.Topology.PiecewiseLinear.DerivedSurfaceCap,
    `DifferentialGeometry.Topology.PiecewiseLinear.DiskBoundaryCollar,
    `DifferentialGeometry.Topology.PiecewiseLinear.DoubleCoverComplex,
    `DifferentialGeometry.Topology.PiecewiseLinear.DoubleCoverExistence,
    `DifferentialGeometry.Topology.PiecewiseLinear.DoubleHalfSpaceChart,
    `DifferentialGeometry.Topology.PiecewiseLinear.DoublePointFibreAgreement,
    `DifferentialGeometry.Topology.PiecewiseLinear.EdgeCrossingBlock,
    `DifferentialGeometry.Topology.PiecewiseLinear.EdgeSideCoordinates,
    `DifferentialGeometry.Topology.PiecewiseLinear.ExistsAnnularSplitBall,
    `DifferentialGeometry.Topology.PiecewiseLinear.ExistsCombinatorialTriangulation,
    `DifferentialGeometry.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative,
    `DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression,
    `DifferentialGeometry.Topology.PiecewiseLinear.FourArcSphere,
    `DifferentialGeometry.Topology.PiecewiseLinear.FourSpokeAbstract,
    `DifferentialGeometry.Topology.PiecewiseLinear.FourSpokeDisk,
    `DifferentialGeometry.Topology.PiecewiseLinear.FourSpokeLabels,
    `DifferentialGeometry.Topology.PiecewiseLinear.FourSpokeSheetPermutation,
    `DifferentialGeometry.Topology.PiecewiseLinear.FourSpokeSphere,
    `DifferentialGeometry.Topology.PiecewiseLinear.FourSpokeSquareWitness,
    `DifferentialGeometry.Topology.PiecewiseLinear.FreeGermVocabulary,
    `DifferentialGeometry.Topology.PiecewiseLinear.GeneralPositionInDouble,
    `DifferentialGeometry.Topology.PiecewiseLinear.GenericDoublePointSheets,
    `DifferentialGeometry.Topology.PiecewiseLinear.GenericPlacementClauses,
    `DifferentialGeometry.Topology.PiecewiseLinear.GenericPlacementSteps,
    `DifferentialGeometry.Topology.PiecewiseLinear.GenericVertexMapLinesPlanes,
    `DifferentialGeometry.Topology.PiecewiseLinear.GluedCellGlobalInvariants,
    `DifferentialGeometry.Topology.PiecewiseLinear.GluedCellInAdaptedChart,
    `DifferentialGeometry.Topology.PiecewiseLinear.GluedDoublePointFaces,
    `DifferentialGeometry.Topology.PiecewiseLinear.GluedEdgeSides,
    `DifferentialGeometry.Topology.PiecewiseLinear.HandleCount,
    `DifferentialGeometry.Topology.PiecewiseLinear.HomologyCocycle,
    `DifferentialGeometry.Topology.PiecewiseLinear.IntervalCylinder,
    `DifferentialGeometry.Topology.PiecewiseLinear.IntervalInterpolation,
    `DifferentialGeometry.Topology.PiecewiseLinear.IntervalMonodromy,
    `DifferentialGeometry.Topology.PiecewiseLinear.KinkedBlockCoordinates,
    `DifferentialGeometry.Topology.PiecewiseLinear.LateralAnnulusLevels,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopClassReparametrization,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.AdaptedCapCollar,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.AdaptedCapMap,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.AdaptedCapPrism,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.AdaptedCapSide,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.AdaptedCapSource,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.AdaptedCleanCap,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchArc,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchCrosscut,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchDescent,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchEndChart,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchTube,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryBranchTubeCharts,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryCandidatesOfCut,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryCaseFromReading,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryCaseFromSource,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryCaseFromTube,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryCaseOfCut,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryCaseReduction,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryCrossing,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryGeneration,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryPush,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundarySurgeryCellPredicate,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryTubeProducerDouble,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryWitnessDoors,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryWordWitness,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryWordWitnessOfCell,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchBoundary,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCapMatching,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCarrier,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCellSheetLabels,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarCoordinates,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarFibers,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarLink,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarMarkedRays,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarQuarterReading,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarRayOwnership,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarSides,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarSourceCharts,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchDeletion,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchDescent,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchInjection,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchPreimage,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchSourceSections,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CellAttachmentKernel,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CellGluing,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOne,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneCollar,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneMarkedChart,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneSource,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneTransport,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneTube,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneTubeCarrier,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchDisjointDescent,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchNestedCell,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchNestedDescent,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeAssembly,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeCapFix,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeCells,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeChain,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeCrosscuts,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeDerivedCells,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeEdges,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeFaceChain,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeMarkedCell,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeModel,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeRealisation,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeSectorDisks,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeSectors,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeSourceCells,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeSourceSubdivision,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeSquareLoop,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeSurfaceProducer,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ComplexityInduction,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CoverComplexity,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CoverNormalSystem,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CoverReduction,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CoverReductionOrientable,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CoverReductionOrientableProducer,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossQuarterTurn,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedCellCrossing,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedCellFields,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedCellPredicate,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedCellReading,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedSourceReading,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedSourceTubeRestriction,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamResolution,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamResolvedCell,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamTube,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamTubePages,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamTubeReading,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamTubeTransverse,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CutAndPaste,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.DescentStepOrientable,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.DoubleBoundaryPush,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.DoubleCoverProjection,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.DoublePointCover,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDisk,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDiskBoundaryWord,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDiskOfDoubleCell,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.EmbeddedDiskTower,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.GeneralPositionInDoubleAssembly,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.InnermostCleanDisk,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.InteriorTwoSided,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LemmaTwo,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LemmaTwoBuffered,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LemmaTwoEndpoint,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LemmaTwoOrientable,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LemmaTwoSpine,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.LiftedImage,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.MarkedBranchChartPL,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.MarkedBranchSurfaceCharts,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.MarkedBranchSurfaceSubdivision,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.MoiseChainPL,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.NormalBasepoint,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.NormalCell,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.NormalCellProperness,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.PolyhedralCell,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundary,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryChart,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryCollar,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryHalfSpace,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryLoop,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryOpenCollar,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedCellInDouble,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedDoubleInvolution,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedDoublePoints,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ResolvedCellNormal,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularSetChartGerm,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularSetLocalModel,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularSetOfCell,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularSetOfCrossing,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularSetTriangulation,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SourceNormalSystem,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SphereCase,
    `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SphereNeighborhood,
    `DifferentialGeometry.Topology.PiecewiseLinear.ManifoldCapping,
    `DifferentialGeometry.Topology.PiecewiseLinear.ManifoldDisjointUnion,
    `DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInteriorConnected,
    `DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInteriorDensity,
    `DifferentialGeometry.Topology.PiecewiseLinear.ManifoldRelativeTopology,
    `DifferentialGeometry.Topology.PiecewiseLinear.MobiusBand,
    `DifferentialGeometry.Topology.PiecewiseLinear.MobiusEmbedding,
    `DifferentialGeometry.Topology.PiecewiseLinear.MobiusManifold,
    `DifferentialGeometry.Topology.PiecewiseLinear.MobiusMappingTorus,
    `DifferentialGeometry.Topology.PiecewiseLinear.MobiusSquareMap,
    `DifferentialGeometry.Topology.PiecewiseLinear.ModelSlide,
    `DifferentialGeometry.Topology.PiecewiseLinear.ModelSlideFwd,
    `DifferentialGeometry.Topology.PiecewiseLinear.ModelSlideLong,
    `DifferentialGeometry.Topology.PiecewiseLinear.NeighborhoodCycle,
    `DifferentialGeometry.Topology.PiecewiseLinear.NeighborhoodCylinder,
    `DifferentialGeometry.Topology.PiecewiseLinear.NeighborhoodEmbedding,
    `DifferentialGeometry.Topology.PiecewiseLinear.NonseparatingPolygonCarrier,
    `DifferentialGeometry.Topology.PiecewiseLinear.NontrivialKernelInSolidTorus,
    `DifferentialGeometry.Topology.PiecewiseLinear.NormalCrossingTransport,
    `DifferentialGeometry.Topology.PiecewiseLinear.NormalizationPreparation,
    `DifferentialGeometry.Topology.PiecewiseLinear.NullhomotopyNeighborhood,
    `DifferentialGeometry.Topology.PiecewiseLinear.OrientableSurfaceEulerParity,
    `DifferentialGeometry.Topology.PiecewiseLinear.OrientationCocycle,
    `DifferentialGeometry.Topology.PiecewiseLinear.PlanarBallExterior,
    `DifferentialGeometry.Topology.PiecewiseLinear.PlaneBoxGraphPerturbation,
    `DifferentialGeometry.Topology.PiecewiseLinear.PolygonCircleParametrization,
    `DifferentialGeometry.Topology.PiecewiseLinear.PolygonGeneratedFromLoops,
    `DifferentialGeometry.Topology.PiecewiseLinear.PolygonGeneratedOrientation,
    `DifferentialGeometry.Topology.PiecewiseLinear.PolygonNeighborhoodOrientation,
    `DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralBallTopology,
    `DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralManifoldTopology,
    `DifferentialGeometry.Topology.PiecewiseLinear.PrismDiskBoundary,
    `DifferentialGeometry.Topology.PiecewiseLinear.PrismLateralCircleSides,
    `DifferentialGeometry.Topology.PiecewiseLinear.ProtectedSubdivisionBlocks,
    `DifferentialGeometry.Topology.PiecewiseLinear.ProtectedSubdivisionClauses,
    `DifferentialGeometry.Topology.PiecewiseLinear.ProtectedSubdivisionInAdaptedChart,
    `DifferentialGeometry.Topology.PiecewiseLinear.ProtectedSubdivisionStarInj,
    `DifferentialGeometry.Topology.PiecewiseLinear.ProtectedSubdivisionTools,
    `DifferentialGeometry.Topology.PiecewiseLinear.RectangleArcPair,
    `DifferentialGeometry.Topology.PiecewiseLinear.RelativeSimplexBoundary,
    `DifferentialGeometry.Topology.PiecewiseLinear.RelativeSimplexBoundaryNeighborhood,
    `DifferentialGeometry.Topology.PiecewiseLinear.RelativeSimplexSubdivision,
    `DifferentialGeometry.Topology.PiecewiseLinear.RuledSurfaceOfPlanePencils,
    `DifferentialGeometry.Topology.PiecewiseLinear.SeamBoundaryHomotopy,
    `DifferentialGeometry.Topology.PiecewiseLinear.SeparatingPolygonDisk,
    `DifferentialGeometry.Topology.PiecewiseLinear.SheetBlockAssembly,
    `DifferentialGeometry.Topology.PiecewiseLinear.SimplexCollapse,
    `DifferentialGeometry.Topology.PiecewiseLinear.SimplicialImageIn,
    `DifferentialGeometry.Topology.PiecewiseLinear.SimplicialPairImage,
    `DifferentialGeometry.Topology.PiecewiseLinear.SimplicialWalkHomotopy,
    `DifferentialGeometry.Topology.PiecewiseLinear.SingularCrossingLocality,
    `DifferentialGeometry.Topology.PiecewiseLinear.SingularCrossingPrecomp,
    `DifferentialGeometry.Topology.PiecewiseLinear.SingularCrossingSource,
    `DifferentialGeometry.Topology.PiecewiseLinear.SingularNormalForm,
    `DifferentialGeometry.Topology.PiecewiseLinear.SolidTorusGeneralPosition,
    `DifferentialGeometry.Topology.PiecewiseLinear.SpanningDiskBallNeighborhood,
    `DifferentialGeometry.Topology.PiecewiseLinear.SpanningDiskCompression,
    `DifferentialGeometry.Topology.PiecewiseLinear.SpanningDiskPrism,
    `DifferentialGeometry.Topology.PiecewiseLinear.SphereComplement,
    `DifferentialGeometry.Topology.PiecewiseLinear.SphereNesting,
    `DifferentialGeometry.Topology.PiecewiseLinear.SphericalShell,
    `DifferentialGeometry.Topology.PiecewiseLinear.SphericalShellCompression,
    `DifferentialGeometry.Topology.PiecewiseLinear.StableCrossingBlock,
    `DifferentialGeometry.Topology.PiecewiseLinear.StableCrossingBlockPerturbation,
    `DifferentialGeometry.Topology.PiecewiseLinear.StableCrossingBlockRecentre,
    `DifferentialGeometry.Topology.PiecewiseLinear.StableCrossingBlockTransfer,
    `DifferentialGeometry.Topology.PiecewiseLinear.StableCrossingBlocksOfWallProductBlocks,
    `DifferentialGeometry.Topology.PiecewiseLinear.StableCrossingDoubleCrossing,
    `DifferentialGeometry.Topology.PiecewiseLinear.StableCrossingNormalizer,
    `DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexMesh,
    `DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexOrientationCocycle,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceAnnulusComplement,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceBoundaryCapping,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCappingSeparation,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleBicollar,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleComplement,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCircleNeighborhood,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCompression,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCompressionSeparation,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCutKernel,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCutting,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceEssentialDisk,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceEulerParity,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceHomology,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceIncompressibility,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSimplyConnected,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitAnnulus,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitBallPair,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitBoundaryTrace,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitCenteredPrism,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitCompatibleSubdivision,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitCurveGluing,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitDiskNeighborhood,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitEndpointDisk,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitLocalTrace,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSplitPrismChart,
    `DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSubcomplexComplement,
    `DifferentialGeometry.Topology.PiecewiseLinear.TameNestedCells,
    `DifferentialGeometry.Topology.PiecewiseLinear.TorusOfOrientableEulerCharZero,
    `DifferentialGeometry.Topology.PiecewiseLinear.TransitionSubdivisionOnOverlap,
    `DifferentialGeometry.Topology.PiecewiseLinear.TransversePlaneCoordinates,
    `DifferentialGeometry.Topology.PiecewiseLinear.TransversePlaneNormalForm,
    `DifferentialGeometry.Topology.PiecewiseLinear.TriangleCrossingBlock,
    `DifferentialGeometry.Topology.PiecewiseLinear.UpperLinkBoundary,
    `DifferentialGeometry.Topology.PiecewiseLinear.UpperLinkSubcomplex,
    `DifferentialGeometry.Topology.PiecewiseLinear.VertexChartTransport,
    `DifferentialGeometry.Topology.PiecewiseLinear.WalkArcPath,
    `DifferentialGeometry.Topology.PiecewiseLinear.WalkMonodromyHomotopy,
    `DifferentialGeometry.Topology.PiecewiseLinear.WalkPathConcatenation,
    `DifferentialGeometry.Topology.PiecewiseLinear.WallChartLocalPicture,
    `DifferentialGeometry.Topology.PiecewiseLinear.WallChartTransition,
    `DifferentialGeometry.Topology.PiecewiseLinear.WallGenericVertexMap,
    `DifferentialGeometry.Topology.PiecewiseLinear.WallProductBlockPerturbation,
    `DifferentialGeometry.Topology.PiecewiseLinear.WallProductBlockTypedTransport,
    `DifferentialGeometry.Topology.PiecewiseLinear.WallProductBlocksOfWallGenericity,
    `DifferentialGeometry.Topology.PiecewiseLinear.WallProductBlocksStableOnFixedSubdivision,
    `DifferentialGeometry.Topology.PiecewiseLinear.WallSystemBlocks,
    `DifferentialGeometry.Topology.PiecewiseLinear.WallSystemCellTopology,
    `DifferentialGeometry.Topology.SimplicialComplex.FaceBarycenter,
    `DifferentialGeometry.Topology.SimplicialComplex.FaceLinkLocalEuler,
    `DifferentialGeometry.Topology.SimplicialComplex.FaceShell,
    `DifferentialGeometry.Topology.SimplicialComplex.FaceShellEulerCharacteristic,
    `DifferentialGeometry.Topology.SimplicialComplex.FaceStar,
    `DifferentialGeometry.Topology.SimplicialComplex.FaceStarContractible,
    `DifferentialGeometry.Topology.SimplicialComplex.GeometricBoundaryPair,
    `DifferentialGeometry.Topology.SimplicialComplex.GeometricManifoldFaceLinks,
    `DifferentialGeometry.Topology.SimplicialComplex.GeometricManifoldLinks,
    `DifferentialGeometry.Topology.SimplicialComplex.VertexFunction,
    `DifferentialGeometry.Topology.SimplicialComplex.VertexLinkLocalEuler,
    `DifferentialGeometry.Topology.SimplicialComplex.VertexStar,
    `DifferentialGeometry.Topology.SimplicialComplex.VertexStarContractible,
    `DifferentialGeometry.Topology.VanKampen.BoundaryCollarInjection]
  let env ← getEnv
  let bad := env.allImportedModuleNames.filter (fun m => forbidden.contains m)
  unless bad.isEmpty do throwError "UNEXPECTED_ORIGINAL_BUNDLE_IMPORT {bad.toList}"
  logInfo m!"PINNED_COMPATIBLE_BOUNDARY_CHECK {env.allImportedModuleNames.size} IMPORTS; FORBIDDEN 0"


open Lean Elab Command in
run_cmd do
  let env ← getEnv
  if env.allImportedModuleNames.contains `RauzyN4.PinnedLoopCertified then
    throwError "ORIGINAL_PINNED_MODULE_MUST_NOT_BE_IMPORTED"
  if (← getOptions).getBool `debug.skipKernelTC false then
    throwError "KERNEL_CHECKING_MUST_REMAIN_ENABLED"
  let inputPath ← findOLean `RauzyN4.PinnedLoopCertified
  let (data, region) ← Lean.readModuleData inputPath
  if data.isModule then throwError "UNEXPECTED_SPLIT_PINNED_METADATA"
  let mut pending : Std.HashMap Name ConstantInfo := {}
  let mut reused : Array Name := #[]
  let mut excludedImplementation : NameSet := {}
  for ci in data.constants do
    match ci with
    | .axiomInfo _ => throwError "AXIOM_REPLAY_INPUT {ci.name}"
    | .quotInfo _ => throwError "QUOTIENT_PRIMITIVE_REPLAY_INPUT {ci.name}"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then
      excludedImplementation := excludedImplementation.insert ci.name
    else if env.contains ci.name then
      reused := reused.push ci.name
    else
      pending := pending.insert ci.name ci
  -- Safe recursive source definitions can have compiler-generated executable
  -- companions. Those companions are not mathematical declarations to replay.
  -- No retained type or proof term may refer to an excluded implementation.
  for (name, ci) in pending.toList do
    for dependency in ci.getUsedConstantsAsSet do
      if excludedImplementation.contains dependency then
        throwError "REPLAY_MATH_REFERENCES_EXCLUDED_IMPLEMENTATION {name}: {dependency}"
  -- The alias is checked by the same kernel replay, before normal export.
  -- No new mathematical declaration is elaborated in the temporary frontend
  -- environment returned by replay; a fresh importing process is required.
  let original := `RauzyN4.PinnedLoopCertified.loop_theorem
  let some originalInfo := pending[original]? |
    throwError "MISSING_PINNED_LOOP_REPLAY_INPUT"
  unless originalInfo.isTheorem do throwError "PINNED_LOOP_INPUT_NOT_THEOREM"
  let target := `RauzyN4.PinnedLoopCompatible.loop_theorem
  if env.contains target || pending.contains target then
    throwError "COMPATIBLE_TARGET_ALREADY_EXISTS"
  let aliasInfo : ConstantInfo := .thmInfo {
    name := target
    levelParams := originalInfo.levelParams
    type := originalInfo.type
    value := mkConst original (originalInfo.levelParams.map Level.param) }
  pending := pending.insert target aliasInfo
  let output ← IO.getStdout
  output.putStrLn s!"PINNED_COMPATIBLE_EXCLUDED_IMPLEMENTATIONS {excludedImplementation.toList}"
  output.putStrLn s!"PINNED_COMPATIBLE_KERNEL_REPLAY_BEGIN {pending.size} NEW; {reused.size} EXISTING"
  output.flush
  let replayed ← Lean.Environment.replay pending env
  unless replayed.mainModule == env.mainModule do
    throwError "KERNEL_REPLAY_CHANGED_CURRENT_MODULE"
  unless replayed.allImportedModuleNames == env.allImportedModuleNames do
    throwError "KERNEL_REPLAY_CHANGED_IMPORTS"
  for (name, ci) in pending.toList do
    let some actual := replayed.toKernelEnv.find? name |
      throwError "MISSING_REPLAYED_CONSTANT {name}"
    unless actual.type == ci.type do throwError "REPLAYED_CONSTANT_TYPE_CHANGED {name}"
    unless actual.levelParams == ci.levelParams do
      throwError "REPLAYED_CONSTANT_UNIVERSES_CHANGED {name}"
  setEnv replayed
  -- This read-only compacted region has no automatic finalizer. It is not
  -- explicitly freed; the compiler can safely serialize the checked terms
  -- before the process exits. No import-header or object-file patch is used.
  let _keepRegion := region
  logInfo m!"PINNED_COMPATIBLE_KERNEL_REPLAY_COMPLETE {pending.size} NEW; {reused.size} EXISTING"
  if replayed.allImportedModuleNames.contains `RauzyN4.PinnedLoopCertified then
    throwError "ORIGINAL_PINNED_MODULE_MUST_NOT_BE_IMPORTED"
  logInfo "PINNED_ORIGINAL_MODULE_NOT_IMPORTED"
  let some ci := replayed.toKernelEnv.find? target |
    throwError "MISSING_COMPATIBLE_LOOP_TARGET"
  unless ci.isTheorem do throwError "COMPATIBLE_LOOP_TARGET_NOT_THEOREM"
  if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_COMPATIBLE_LOOP_TARGET"
  let axs ← Lean.collectAxioms target
  for ax in axs do
    unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
      throwError "UNPAID_COMPATIBLE_LOOP_AXIOM {ax}"
  logInfo m!"PINNED_COMPATIBLE_TARGET_ACCEPTED {axs.toList}"

/- The normal legacy-module exporter writes the checked kernel map's local
constants. The downstream original-object consumer must import this resulting
object in a new process, resolve the alias normally, and repeat its axiom audit.
No unchecked insertion, private environment constructor, or object patch is
used to make the replayed declarations visible. -/

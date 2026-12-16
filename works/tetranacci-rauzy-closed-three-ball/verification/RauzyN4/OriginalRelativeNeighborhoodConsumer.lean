import RauzyN4.RelativeNeighborhoodCapLeaves

/-! Independent literal consumers. The NEW neighborhood is a manifold;
the old polyhedron is NOT renamed a manifold. No original-end injection or
completion is silently added to the constructed output. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRelativeNeighborhoodConsumer
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalRetractiveLayer PolyhedralGeneratorGoal RelativeNeighborhoodGoal
open OriginalNeighborhoodGoal UniformManifoldNeighborhoodGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem consume_frozen_relative:FrozenRelativeNeighborhood (E:=R3Coordinates):=
  OriginalRelativeNeighborhoodCertified.original_frozen_relative

theorem consume_frozen_original:FrozenOriginalThickening:=
  OriginalRelativeNeighborhoodCertified.original_frozen_original

theorem consume_frozen_uniform:FrozenUniformOriginalManifold:=
  OriginalRelativeNeighborhoodCertified.original_frozen_uniform

variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)
variable (d:Reduction C D i b)(R:Realization d.data){V:Set R3Coordinates}
variable (N:Neighborhood R.carrier d.source.carrier V)

theorem consume_real_three_manifold:IsCombinatorialManifoldWithBoundary 3 N.complex:=N.manifold

theorem consume_same_protected_root:
    RelativeInnerCoreGoal.Protected (rootCoordinates C i) (core C D i b d R N):=
  OriginalManifoldNeighborhood.root_protected C D i b d R N

theorem consume_smallness:N.complex.space⊆V:=N.small

theorem consume_original_core_bijection (x:OriginalPolyhedralGeneratorGoal.network C D i b d R):
    Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion (coreInImage C D i b d R N)) x):=
  OriginalNeighborhoodRelations.original_core_inclusion_bijective C D i b d R N x

theorem consume_exact_original_end_kernel (x:OriginalPolyhedralGeneratorGoal.network C D i b d R):
    ((FundamentalGroup.map (ContinuousMap.inclusion ((coreInImage C D i b d R N).trans
      (inOriginalEnd C D i b d R N))) x).ker).map
      (FundamentalGroup.map (ContinuousMap.inclusion (coreInImage C D i b d R N)) x)=
    (FundamentalGroup.map (ContinuousMap.inclusion (inOriginalEnd C D i b d R N))
      (Set.inclusion (coreInImage C D i b d R N) x)).ker:=
  OriginalNeighborhoodRelations.original_end_kernel_image C D i b d R N x

theorem consume_old_piece_retraction (a:ConnectedComponents d.data.terminal.carrier):
    ∃hsub:piece C D i b d a⊆image C D i b d R N,
      ∃r:C(image C D i b d R N,piece C D i b d a),Function.LeftInverse r (Set.inclusion hsub):=
  OriginalManifoldNeighborhood.old_piece_retracts C D i b d R N a

theorem consume_original_end_surjection (hg:OriginalPolyhedralGeneratorGoal.EndGeneration C D i b d R):
    ∀x:image C D i b d R N,Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inOriginalEnd C D i b d R N)) x):=
  OriginalNeighborhoodRelations.all_original_end_generators C D i b d R N hg

/-- This compares neighborhoods of ONE fixed core, not changing end cores. -/
theorem consume_nested_actual_bijection {V':Set R3Coordinates}
    (N':Neighborhood R.carrier d.source.carrier V')(hNN':N.complex.space⊆N'.complex.space)(x:R.carrier):
    Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion hNN') (Set.inclusion N.core_inside x)):=
  FixedCoreNeighborhoodComparison.nested_actual_map_bijective N N' hNN' x

end RauzyN4.OriginalRelativeNeighborhoodConsumer

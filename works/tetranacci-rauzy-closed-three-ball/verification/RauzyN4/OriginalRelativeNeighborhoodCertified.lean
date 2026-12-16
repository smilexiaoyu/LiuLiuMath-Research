import RauzyN4.OriginalNeighborhoodRelations
import RauzyN4.FixedCoreNeighborhoodComparison
import RauzyN4.FrozenUniformManifoldNeighborhoodGoal

/-! Canonical result: a genuine relative compact connected PL 3-manifold
neighborhood of the SAME original generator, with the SAME root component,
strong deformation onto that generator, all old component retractions and
actual original-end kernel identity. The kernel is NOT asserted trivial. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRelativeNeighborhoodCertified
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRetractiveLayer PolyhedralGeneratorGoal
open RelativeNeighborhoodGoal OriginalNeighborhoodGoal UniformManifoldNeighborhoodGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

theorem original_frozen_relative:FrozenRelativeNeighborhood (E:=R3Coordinates):=
  RelativeNeighborhoodProduction.original_frozen_neighborhood

theorem original_frozen_original:FrozenOriginalThickening:=
  OriginalManifoldNeighborhood.original_frozen_thickening

theorem original_frozen_uniform:FrozenUniformOriginalManifold:=by
  intro O hO p hp hSF hno
  obtain ⟨M,hM⟩:=OriginalRetractiveGeneratorCertified.original_frozen_uniform_polyhedral O hO p hp hSF hno
  refine ⟨M,?_⟩
  intro m hm
  obtain ⟨N,hmN,hN⟩:=hM m hm
  refine ⟨N,hmN,?_⟩
  intro n hn i
  dsimp only
  intro b
  obtain ⟨d,R,_,hg,hr⟩:=hN n hn i b
  obtain ⟨T,hT⟩:=original_frozen_original O hO p hp _ _ i b d R univ isOpen_univ (subset_univ _)
  exact ⟨d,R,T,hT,OriginalNeighborhoodRelations.all_original_end_generators _ _ i b d R T hg,hr⟩

end RauzyN4.OriginalRelativeNeighborhoodCertified

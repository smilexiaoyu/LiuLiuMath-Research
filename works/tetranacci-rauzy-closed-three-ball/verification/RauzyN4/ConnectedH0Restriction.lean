import RauzyN4.OriginalLocalDualityCertified
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCohomologyVanishing

/-! Degree-zero restriction onto a nonempty path-connected source is
surjective via constants on the entire target, even when the target is
disconnected. The same fact kills the degree-zero relative connecting map
and gives injection of relative degree-one cohomology into absolute
degree-one cohomology. No local contractibility or ANR hypothesis is used. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.OpenCoverH1Detection
set_option autoImplicit false
set_option Elab.async false

theorem zero_cohomology_pullback_surjective
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (f : ContinuousMap X Y) :
    Function.Surjective (integralSingularCohomologyMap 0 f) := by
  intro α
  let z := integralSingularCohomologyZeroEquiv X α
  refine ⟨z • integralSingularCohomologyUnit Y, ?_⟩
  rw [map_zsmul, integralSingularCohomologyMap_unit,
    ← integralSingularCohomologyZeroEquiv_symm_apply]
  exact (integralSingularCohomologyZeroEquiv X).symm_apply_apply α

theorem relative_to_absolute_one_injective
    {X : Type} [TopologicalSpace X] (A : Set X) [PathConnectedSpace A] :
    Function.Injective (integralRelativeToAbsoluteCohomology 1 A) := by
  have hzero : integralRelativeCohomologyConnecting 0 A = 0 := by
    ext α
    exact (integralRelativeCohomology_exact_subspace 0 A α).mpr
      (zero_cohomology_pullback_surjective (singularSubspaceInclusion A) α)
  have he := integralRelativeCohomology_exact_relative 0 A
  rw [hzero, LinearMap.exact_zero_iff_injective] at he
  exact he

end RauzyN4.OpenCoverH1Detection

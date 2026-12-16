import RauzyN4.SharedCompactSupportConnecting

/-! Genuine cross-compactum naturality and zero detection, for the fixed
integer complement comparison and the independently defined original maps. -/
noncomputable section
open Set Topology TopologicalSpace Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.IntegralDualityNaturalityCertified
open IntegralComplementRestriction SharedCompactSupportGeometry SharedCompactSupportConnecting
open R148IntegerNeighborhoodCohomology R148SphereNeighborhoodCompactCohomology
open R148SphereNeighborhoodSupportComparison IntegerDegreeOneComparison
open IntegralComplementDegreeOneCertified R148AmbientCapNaturality
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {K L : Set SphereThree}

/-- The common-support stage identities descend to the actual full colimit. -/
theorem compact_comparison_natural (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L) :
    (compactExtension hKL hL).comp (neighborhoodToCompact L hL) =
      (neighborhoodToCompact K hK).comp (restrict hKL 1) := by
  apply LinearMap.ext
  intro z
  obtain ⟨C,x,rfl⟩ := SharedCompactSupportGeometry.exists_support_representative L z
  simp only [LinearMap.comp_apply, neighborhoodToCompact_supportNeighborhood,
    restrict_support_representative]
  exact support_stage_natural hK hL hKL C x

/-- The original inclusion of complements, the original neighborhood
restriction, and the SAME accepted cap dualities commute. -/
theorem complement_natural (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L) :
    (integralSingularHomologyMap 1 (complementInclusion hKL)).comp
        (complementEquiv L hL).toLinearMap =
      (complementEquiv K hK).toLinearMap.comp (restrict hKL 1) := by
  apply LinearMap.ext
  intro z
  change integralSingularHomologyMap 1
    (ContinuousMap.inclusion (compl_subset_compl.mpr hKL))
    ((sphereThreeOpenHc2H1 Lᶜ hL.isOpen_compl).duality (neighborhoodToCompact L hL z)) =
      (sphereThreeOpenHc2H1 Kᶜ hK.isOpen_compl).duality
        (neighborhoodToCompact K hK (restrict hKL 1 z))
  rw [sphereThree_open_Hc2_H1_natural_apply Lᶜ Kᶜ hL.isOpen_compl hK.isOpen_compl
    (compl_subset_compl.mpr hKL)]
  exact congrArg (sphereThreeOpenHc2H1 Kᶜ hK.isOpen_compl).duality
    (LinearMap.congr_fun (compact_comparison_natural hK hL hKL) z)

theorem original_frozen_goal : IntegralDualityNaturalityGoal.IntegralDualityNaturalityGoal :=
  fun _ _ hK hL hKL => complement_natural hK hL hKL

/-- No finite generation or local contractibility of K or L is required. -/
theorem zero_iff (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L) :
    integralSingularHomologyMap 1 (complementInclusion hKL) = 0 ↔ restrict hKL 1 = 0 := by
  constructor
  · intro hz
    apply LinearMap.ext
    intro z
    apply (complementEquiv K hK).injective
    rw [LinearMap.zero_apply, map_zero]
    have h := LinearMap.congr_fun (complement_natural hK hL hKL) z
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hz,
      LinearMap.zero_apply] using h.symm
  · intro hz
    apply LinearMap.ext
    intro y
    obtain ⟨z,rfl⟩ := (complementEquiv L hL).surjective y
    have h := LinearMap.congr_fun (complement_natural hK hL hKL) z
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hz,
      LinearMap.zero_apply, map_zero] using h

theorem original_zero_detection_goal : IntegralDualityNaturalityGoal.IntegralDualityZeroDetectionGoal :=
  fun _ _ hK hL hKL => zero_iff hK hL hKL

/-- Equality of the actual kernels under the fixed source coordinate. -/
theorem kernel_detection (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L)
    (z : NeighborhoodCohomology (subsetEmbedding L) 1) :
    integralSingularHomologyMap 1 (complementInclusion hKL) (complementEquiv L hL z) = 0 ↔
      restrict hKL 1 z = 0 := by
  have h := LinearMap.congr_fun (complement_natural hK hL hKL) z
  change integralSingularHomologyMap 1 (complementInclusion hKL) (complementEquiv L hL z) =
    complementEquiv K hK (restrict hKL 1 z) at h
  rw [h, (complementEquiv K hK).map_eq_zero_iff]

theorem previous_boundary_geometry_retained : BoundaryObstacleGoal.OriginalBoundaryObstacleGoal :=
  BoundaryDualityCertified.original_obstacle_overlap

theorem previous_kernel_reduction_retained : BoundaryIntegerKernelGoal.BoundaryIntegerH1SufficesGoal :=
  BoundaryIntegerKernelCertified.original_frozen_goal

end RauzyN4.IntegralDualityNaturalityCertified

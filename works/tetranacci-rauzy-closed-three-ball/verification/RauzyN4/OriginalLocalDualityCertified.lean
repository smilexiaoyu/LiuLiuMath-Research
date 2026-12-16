import RauzyN4.ActualSideHomologyIsolation

/-! Original Euclidean windows, both actual open sides, and the canonical
cross-compactum integer duality. Only the CLOSED-COVER VANISHING input
remains in the final local-H1 corollary; it is visibly not asserted here. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalLocalDualityCertified
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open ActualComplementWindows IntegralComplementRestriction
open ActualWindowDualityGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem chart_homology_square (p : Space3) {r s : ℝ} (hrs : r ≤ s) :
    (integralSingularHomologyMap 1 (complementInclusion (removed_mono p hrs))).comp
        (integralSingularHomologyMap 1 (windowMap p r)) =
      (integralSingularHomologyMap 1 (windowMap p s)).comp
        (integralSingularHomologyMap 1 (windowInclusion p hrs)) := by
  have h := congrArg (integralSingularHomologyMap 1) (window_square p hrs)
  simpa only [integralSingularHomologyMap_comp] using h

theorem window_complement_zero_iff (p : Space3) (r s : ℝ) (hrs : r ≤ s) :
    integralSingularHomologyMap 1 (windowInclusion p hrs) = 0 ↔
      integralSingularHomologyMap 1 (complementInclusion (removed_mono p hrs)) = 0 := by
  have hn := chart_homology_square p hrs
  constructor
  · intro hz
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (SaturatedIntegralHomology.homeomorph_bijective (windowEquiv p r) 1).surjective y
    have he := LinearMap.congr_fun hn x
    simpa only [windowMap,LinearMap.comp_apply,hz,LinearMap.zero_apply,map_zero] using he
  · intro hz
    apply LinearMap.ext
    intro x
    apply (SaturatedIntegralHomology.homeomorph_bijective (windowEquiv p s) 1).injective
    simp only [LinearMap.zero_apply,map_zero]
    have he := LinearMap.congr_fun hn x
    simpa only [windowMap,LinearMap.comp_apply,hz,LinearMap.zero_apply] using he.symm

/-- Exact zero detection on the ORIGINAL Euclidean ball-complement map. -/
theorem original_window_goal : OriginalWindowZeroDetectionGoal := by
  intro p r s hrs
  exact (window_complement_zero_iff p r s hrs).trans
    (IntegralDualityNaturalityCertified.zero_iff
      (removed_closed p s) (removed_closed p r) (removed_mono p hrs))

theorem original_side_goal : OriginalSideRestrictionGoal :=
  ActualSideHomologyIsolation.zero_on_each_side

/-- One original radius works for BOTH actual sides, with all components
kept. The displayed neighborhood restriction vanishing is still an input. -/
theorem original_boundary_restriction_suffices : BoundaryRestrictionSufficesGoal := by
  intro h inside p hp s hs
  obtain ⟨r,hr,hrs,hkill⟩ := h p hp s hs
  exact ⟨r,hr,hrs,original_side_goal p r s hrs
    ((original_window_goal p r s hrs).mpr hkill) inside⟩

/-- Entire existing chain/kernel machinery is consumed unchanged. -/
theorem both_sides_kernel_perfection_of_boundary_restriction
    (h : OriginalBoundaryNeighborhoodRestriction) :
    ∀ (inside : Bool) (O : Set Space3), IsOpen O → ∀ a : ↥(openSide inside ∩ O),
      (commutator (localKernel inside O a)).map (localKernel inside O a).subtype =
        localKernel inside O a :=
  BoundaryIntegerKernelCertified.both_sides_perfection_of_boundary_H1
    (original_boundary_restriction_suffices h)

theorem cross_compactum_naturality_retained :
    IntegralDualityNaturalityGoal.IntegralDualityNaturalityGoal :=
  IntegralDualityNaturalityCertified.original_frozen_goal

theorem all_positive_degree_saturated_injection_retained : SaturatedHomologyGoal.SaturatedInclusionGoal :=
  SaturatedIntegralHomology.original_frozen_goal

theorem original_boundary_sphere_retained : Goals.RelativeBoundarySphere :=
  R148BoundarySphereGluing.relative_boundary_sphere

theorem actual_closed_cover_geometry_retained : BoundaryObstacleGoal.OriginalBoundaryObstacleGoal :=
  OriginalBoundaryObstacle.original_frozen_goal

theorem original_global_complement_H1_retained :
    IntegralComplementDegreeOneGoal.OriginalCompactifiedComplementH1Goal :=
  IntegralComplementDegreeOneCertified.original_compactified_complement_H1

end RauzyN4.OriginalLocalDualityCertified

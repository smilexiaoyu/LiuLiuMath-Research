import RauzyN4.OriginalBoundarySurfaceGerm

/-! Actual closed-surface boundary, full finite decomposition, cofinal
separated neighborhoods and the canonical surface component of an original
two-sided germ. TerminalCompletion and PRODUCT collar existence remain unpaid. -/
noncomputable section
namespace RauzyN4.OriginalSurfaceGermCertified
set_option autoImplicit false
set_option Elab.async false

theorem actual_boundary_surface :
    CompletionBoundarySurfaceGoal.FrozenActualBoundarySurfaceGoal :=
  CompletionBoundarySurfaceCertified.actual_boundary_surface

theorem actual_complete_surface_decomposition :
    CompletionBoundaryDecompositionGoal.FrozenBoundaryDecompositionGoal :=
  CompletionBoundarySurfaceCertified.actual_complete_surface_decomposition

theorem actual_uniform_component_capture :
    CompletionBoundaryApproachGoal.FrozenBoundaryApproachGoal :=
  CompletionBoundarySurfaceCertified.actual_uniform_component_capture

theorem original_canonical_surface_germ :
    OriginalSurfaceGermGoal.FrozenOriginalSurfaceGermGoal :=
  OriginalBoundarySurfaceGerm.original_frozen_goal

theorem inherited_original_M1_criterion :
    EndImageFillingGoal.LocalGoodFactorizations ↔ EndImageFillingGoal.OriginalTwoSidedM1 :=
  CompletionBoundarySurfaceCertified.inherited_original_M1_exact_criterion

theorem inherited_original_boundary_sphere : Goals.RelativeBoundarySphere :=
  CompletionBoundarySurfaceCertified.inherited_original_boundary_sphere

end RauzyN4.OriginalSurfaceGermCertified

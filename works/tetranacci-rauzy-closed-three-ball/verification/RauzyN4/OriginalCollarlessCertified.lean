import RauzyN4.TerminalToOriginalSurfaceFactorization
import RauzyN4.CollarlessOriginalFilling
import RauzyN4.RelativeCompletionExtension

/-! Corrected written route, now with ACTUAL collarless geometry.
Constructed: relative inward motion, exact inclusion homotopy equivalence,
controlled boundary retractions, and original pi1 surface factorization.
Unpaid: TerminalCompletion, the general surface-group theorem, unconditional
original M1 and the final ambient-ball theorem. No product collar is claimed. -/
noncomputable section
namespace RauzyN4.OriginalCollarlessCertified
set_option autoImplicit false
set_option Elab.async false

theorem relative_inward_homotopy : CompletionInwardGoal.FrozenRelativeInwardHomotopyGoal :=
  CompletionInwardComposition.original_frozen_goal

theorem actual_inclusion_homotopy_equivalence :
    CompletionInwardGoal.FrozenActualInclusionHomotopyEquivalenceGoal :=
  CompletionInteriorHomotopyEquivalence.original_frozen_goal

theorem actual_boundary_neighborhood_retraction :
    CompletionRetractionGoal.FrozenBoundaryRetractionGoal :=
  CompletionBoundaryRetraction.original_frozen_goal

theorem actual_surface_pi1_factorization :
    CompletionSurfaceFactorGoal.FrozenActualSurfaceFactorizationGoal :=
  ActualCompletionSurfaceFactorization.original_frozen_goal

theorem original_germ_surface_factorization :
    OriginalCollarlessFactorGoal.FrozenOriginalCollarlessSurfaceFactorGoal :=
  OriginalCollarlessSurfaceFactorization.original_frozen_goal

theorem terminal_to_original_window_factorization :
    TerminalSurfaceFactorGoal.FrozenTerminalToSurfaceFactorGoal :=
  TerminalToOriginalSurfaceFactorization.original_frozen_goal

theorem same_original_kernel_to_exact_filling :
    CollarlessOriginalFillingGoal.FrozenCollarlessOriginalFillingGoal :=
  CollarlessOriginalFilling.original_frozen_goal

theorem inherited_original_M1_criterion :
    EndImageFillingGoal.LocalGoodFactorizations ↔ EndImageFillingGoal.OriginalTwoSidedM1 :=
  OriginalSurfaceGermCertified.inherited_original_M1_criterion

theorem inherited_original_boundary_sphere : Goals.RelativeBoundarySphere :=
  OriginalSurfaceGermCertified.inherited_original_boundary_sphere

end RauzyN4.OriginalCollarlessCertified

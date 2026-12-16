import RauzyN4.OriginalProductEndImageFilling
import RauzyN4.OriginalLocalFactorizationCriterion
import RauzyN4.FreeTargetImageDetection

/-! Corrected written-proof route: original local kernel IMAGE -> exact M1.
Unconditional: uniform all-good-target detection for both original sides.
Conditional: actual good factorization / supplied product ends -> exact disks.
TerminalCompletion, actual surface-end existence, the general closed-surface
no-perfect-subgroup theorem, original M1 and the ball theorem remain unpaid. -/
noncomputable section
namespace RauzyN4.OriginalEndImageCertified
set_option autoImplicit false
set_option Elab.async false

theorem uniform_small_source_detection :
    EndImageFillingGoal.UniformSmallSourceDetectionGoal :=
  OriginalKernelImageDetection.uniform_small_source_detection

theorem uniform_original_ball_detection :
    OriginalBallDetectionGoal.UniformOriginalBallDetectionGoal :=
  UniformOriginalBallDetection.original_frozen_goal

theorem original_image_to_exact_filling :
    EndImageFillingGoal.UniformOpenSideFillingGoal :=
  UniformOriginalOpenSideFilling.original_frozen_goal

theorem actual_product_end_image_to_filling :
    ProductEndImageGoal.FrozenProductEndImageFillingGoal :=
  OriginalProductEndImageFilling.original_frozen_goal

theorem original_M1_exact_criterion :
    ProductEndImageGoal.FrozenLocalFactorizationEquivalenceGoal :=
  OriginalLocalFactorizationCriterion.original_frozen_goal

theorem free_target_no_perfect_subgroups : FreeTargetGoal.FrozenFreeTargetGoal :=
  FreeTargetImageDetection.original_free_target_goal

theorem inherited_original_phase_bridge :
    OriginalKernelPhaseBridgeGoal.FrozenOriginalKernelPhaseBridgeGoal :=
  OriginalKernelGeometryCertified.original_frozen_phase_bridge

theorem inherited_original_boundary_sphere : Goals.RelativeBoundarySphere :=
  R148BoundarySphereGluing.relative_boundary_sphere

end RauzyN4.OriginalEndImageCertified

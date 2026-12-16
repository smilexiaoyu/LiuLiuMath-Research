import RauzyN4.OriginalSurfaceModelDetection

/-! Unconditional algebra for ALL standard closed-surface presentations;
actual original-object detector vanishing is also unconditional.
General actual C0 surface pi1 recognition, TerminalCompletion, unconditional
M1 and the final ambient ball remain unpaid. -/
noncomputable section
namespace RauzyN4.SurfacePresentationCertified
open SurfacePresentationGoal StandardSurfaceModels
set_option autoImplicit false
set_option Elab.async false

theorem one_relator_no_perfect_subgroups : FrozenSurfacePresentationGoal :=
  FreeKernelPerfectExclusion.original_frozen_goal

theorem actual_integer_character_free_kernel : FrozenSurfaceKernelGoal :=
  SurfacePresentationKernel.original_frozen_goal

theorem squares_no_perfect_subgroups : FrozenSquarePresentationGoal :=
  NonorientablePresentation.original_frozen_goal

theorem all_standard_surface_models (k : Kind) :
    EndImageFillingGoal.NoPerfectSubgroups (GroupOf k) :=
  every_standard_model_noPerfect k

def orientable_normal_form (n : ℕ) :
    Orientable n ≃* SurfaceFreeShift.Model false (handleWord n) :=
  SurfacePresentationNormalForm.presentationEquivModel false (handleWord n)

def nonorientable_normal_form (n : ℕ) :
    Nonorientable n ≃* SurfaceFreeShift.Model true (crosscapWord n) :=
  SurfaceExactKernel.squareEquivModel (crosscapWord n)

theorem original_all_surface_model_detectors :
    OriginalSurfaceModelGoal.FrozenOriginalAllSurfaceDetectorsGoal :=
  OriginalSurfaceModelDetection.original_all_surface_detectors

theorem conditional_original_uniform_filling :
    OriginalSurfaceModelGoal.FrozenPresentationToOriginalM1Goal :=
  OriginalSurfaceModelDetection.original_uniform_filling_from_presentations

theorem inherited_original_M1_two_obligations :
    OriginalM1TwoObligationsGoal.FrozenOriginalM1TwoObligationsGoal :=
  OriginalCollarlessM1Certified.original_M1_from_two_obligations

theorem inherited_original_boundary_sphere : Goals.RelativeBoundarySphere :=
  OriginalCollarlessM1Certified.inherited_original_boundary_sphere

end RauzyN4.SurfacePresentationCertified

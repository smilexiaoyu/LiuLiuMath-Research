import RauzyN4.UniformOriginalBoundaryFilling

/-! The collarless mainline now reaches exact original M1 and a single
boundary-wide, two-sided filling radius under TWO visible general inputs.
Neither input, Bing tameness nor the ball theorem is asserted unconditionally. -/
noncomputable section
namespace RauzyN4.OriginalCollarlessM1Certified
set_option autoImplicit false
set_option Elab.async false

theorem original_M1_from_two_obligations :
    OriginalM1TwoObligationsGoal.FrozenOriginalM1TwoObligationsGoal :=
  OriginalM1TwoObligations.original_frozen_goal

theorem uniform_original_boundary_from_two_obligations
    (ht : CapTreeCompletion.TerminalCompletion)
    (hs : OriginalM1TwoObligationsGoal.ClosedSurfaceGroupPrinciple) :
    UniformBoundaryFillingGoal.UniformOriginalBoundaryFilling :=
  UniformOriginalBoundaryFilling.original_uniform_filling_of_two_obligations ht hs

theorem compactness_uniformization :
    UniformBoundaryFillingGoal.FrozenUniformBoundaryFillingGoal :=
  UniformOriginalBoundaryFilling.original_frozen_goal

theorem constructed_actual_surface_factorization :
    CompletionSurfaceFactorGoal.FrozenActualSurfaceFactorizationGoal :=
  OriginalCollarlessCertified.actual_surface_pi1_factorization

theorem constructed_relative_inward_homotopy :
    CompletionInwardGoal.FrozenRelativeInwardHomotopyGoal :=
  OriginalCollarlessCertified.relative_inward_homotopy

theorem constructed_boundary_neighborhood_retraction :
    CompletionRetractionGoal.FrozenBoundaryRetractionGoal :=
  OriginalCollarlessCertified.actual_boundary_neighborhood_retraction

theorem inherited_original_boundary_sphere : Goals.RelativeBoundarySphere :=
  OriginalCollarlessCertified.inherited_original_boundary_sphere

end RauzyN4.OriginalCollarlessM1Certified

import RauzyN4.SameKernelIntegralBoundary

/-! Actual controlled whole-map nullhomotopy and integral-boundary
membership in the commutator of the SAME original local kernel.
No replacement-space existence, small integral fillings, perfectness of the
entire kernel, Tucker compactification, or ball conclusion is asserted. -/
noncomputable section
namespace RauzyN4.SameKernelHomotopyCertified
open SameKernelHomotopyGoal SameKernelCommutatorGoal
set_option autoImplicit false
set_option Elab.async false

theorem original_frozen_goal :
    CompactWholeMapHomotopyGoal ∧ OriginalDiskReplacementGoal ∧ OriginalSameKernelCommutatorGoal :=
  ⟨CompactWholeMapHomotopy.original_frozen_goal,
    OriginalDiskReplacement.original_frozen_goal,
    SameKernelIntegralBoundary.original_frozen_goal⟩

theorem inherited_end_bridge : OriginalProductEndGoal.OriginalProductEndFactorizationGoal :=
  CompletionEndCaptureCertified.original_frozen_goal

theorem inherited_terminal_forest : GeneratorTerminalForestGoal.FrozenGeneratorTerminalForestGoal :=
  TerminalForestCertified.original_frozen_goal

theorem inherited_original_boundary_sphere : Goals.RelativeBoundarySphere :=
  R148BoundarySphereGluing.relative_boundary_sphere

end RauzyN4.SameKernelHomotopyCertified

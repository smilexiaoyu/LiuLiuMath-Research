import RauzyN4.FrozenOriginalProductEndGoal

/-! Original boundary-point/all-scales end capture and literal product-end
factorization, CONDITIONAL on the supplied compact completion and actual
product end coordinates. The prior terminal forest is retained unchanged. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.CompletionEndCaptureCertified
open CompletionGluing RelativeSurfaceGeometry GeneratorTerminalForestGoal
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
open OriginalCompletionEndCapture OriginalEndUniqueness EndInclusionFactorization
open OriginalProductEndGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem original_product_end_factorization : OriginalProductEndFactorizationGoal := by
  intro central hc inside p hp U hU r hr hcap c ι V hV hd hb S _ e ε hε
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcatch, hsmall, hsub, i, hi, C, hforest⟩ :=
    original_end_capture central hc inside p hp U hU r hr hcap c ι V hV hd hb ε hε
  have hiAt : CapturesAt U p c (V i) := by
    refine ⟨δ, hδ, ?_⟩
    intro x hx
    exact hi ⟨x.val, hcatch ⟨hU x.property, hx⟩⟩
  refine ⟨q, A, a, δ, hδ, hA, ha, hcatch, hsmall, hsub, i, hi, ?_, ⟨C, hforest⟩, ?_⟩
  · intro j hj
    exact capturesAt_unique central hc inside p hp U r hr hcap c V hd hj hiAt
  · intro b
    exact product_end_pi1_factorization hsub c (V i) hi (e i) b

theorem original_frozen_goal : OriginalProductEndFactorizationGoal :=
  original_product_end_factorization

/-- Historical result rechecked in this environment. This does NOT imply
ambient tameness or the original closed three-ball target. -/
theorem boundary_sphere_retained : RauzyN4.Goals.RelativeBoundarySphere :=
  RauzyN4.R148BoundarySphereGluing.relative_boundary_sphere

theorem prior_terminal_forest_retained :
    GeneratorTerminalForestGoal.FrozenGeneratorTerminalForestGoal :=
  TerminalForestCertified.original_frozen_goal

end RauzyN4.CompletionEndCaptureCertified

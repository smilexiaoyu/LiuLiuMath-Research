import RauzyN4.FrozenOriginalEndCaptureGoal
import RauzyN4.CompletionEndCapture

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.OriginalCompletionEndCapture
open CompletionGluing RelativeSurfaceGeometry GeneratorTerminalForestGoal
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem frontier_not_side (central : Z4) (inside : Bool) (p : stablePlane)
    (hp : p ∈ frontier (planeTranslate central)) : p ∉ side central inside := by
  cases inside with
  | false =>
    change p ∉ (planeTranslate central)ᶜ
    exact fun hx => hx ((planeTranslate_isClosed central).closure_eq ▸ hp.1)
  | true =>
    change p ∉ interior (planeTranslate central)
    exact hp.2

theorem original_end_capture : OriginalEndCaptureGoal.OriginalEndCaptureGoal := by
  intro central hc inside p hp U hU r hr hcap c ι V hV hd hb ε hε
  have hpU : p ∉ U := fun hx => frontier_not_side central inside p hp (hU hx)
  obtain ⟨η, hη, hsmallend⟩ :=
    CompletionEndCapture.single_end_capture U p hpU c ι V hV hd hb
  let ρ := min ε (min r η)
  have hρ : 0 < ρ := lt_min hε (lt_min hr hη)
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcatch, hsmall, C, hforest⟩ :=
    TerminalForestCertified.original_both_sides_terminal_forest
      central hc inside p hp ρ hρ
  let W := pathComponentIn (interior (carrier A)) a
  have hsub : W ⊆ U := by
    intro x hx
    have hs := hsmall hx
    exact hcap ⟨hs.1, Metric.ball_subset_ball
      ((min_le_right ε (min r η)).trans (min_le_left r η)) hs.2⟩
  have hWη : W ⊆ U ∩ Metric.ball p η := by
    intro x hx
    exact ⟨hsub hx, Metric.ball_subset_ball
      ((min_le_right ε (min r η)).trans (min_le_right r η)) (hsmall hx).2⟩
  have hconn : IsConnected W := (isPathConnected_pathComponentIn ha).isConnected
  obtain ⟨i, hi⟩ := hsmallend W hWη hconn
  refine ⟨q, A, a, δ, hδ, hA, ha, hcatch, ?_, hsub, i, ?_, C, hforest⟩
  · intro x hx
    exact ⟨(hsmall hx).1, Metric.ball_subset_ball (min_le_left ε (min r η))
      (hsmall hx).2⟩
  · intro x
    exact hi x

theorem original_frozen_goal : OriginalEndCaptureGoal.OriginalEndCaptureGoal :=
  original_end_capture

end RauzyN4.OriginalCompletionEndCapture

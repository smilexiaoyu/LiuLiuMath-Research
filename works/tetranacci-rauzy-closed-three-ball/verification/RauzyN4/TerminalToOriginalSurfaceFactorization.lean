import RauzyN4.FrozenTerminalSurfaceFactorGoal
import RauzyN4.OriginalCollarlessSurfaceFactorization

/-! All geometric factorization obligations below TerminalCompletion are now
produced on the original finite-cell capture. A product collar is not needed.
TerminalCompletion is an explicit parameter, never asserted here. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.TerminalToOriginalSurfaceFactorization
open CompletionGluing CompletionBoundaryCharts CompletionBoundaryDecompositionGoal
open CompletionSurfaceFactorGoal GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
open TerminalSurfaceFactorGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem original_frozen_goal : FrozenTerminalToSurfaceFactorGoal := by
  intro hTerminal central hc inside p hp epsilon hepsilon
  obtain ⟨q,A,a,r,hr,hA,ha,hcatch,hsmall,C,hforest⟩ :=
    TerminalForestCertified.original_both_sides_terminal_forest
      central hc inside p hp epsilon hepsilon
  let U : Set stablePlane := pathComponentIn (interior (carrier A)) a
  have hU : U ⊆ side central inside ∩ Metric.ball p epsilon := hsmall
  have hside : U ⊆ side central inside := hU.trans inter_subset_left
  have hcatch' : side central inside ∩ Metric.ball p (min r epsilon) ⊆ U := by
    intro x hx
    exact hcatch ⟨hx.1,Metric.ball_subset_ball (min_le_left r epsilon) hx.2⟩
  obtain ⟨c,bc⟩ := CapTreeCompletion.actual_component_boundaryCompletion hTerminal q A hA a ha
  obtain ⟨i,hgerm,D,delta,hd,hdr,hAU,hf,hfactor⟩ :=
    OriginalCollarlessSurfaceFactorization.original_frozen_goal
      central hc inside p hp U hside (min r epsilon) (lt_min hr hepsilon) hcatch' c bc
  refine ⟨delta,hd,hdr.trans (min_le_right r epsilon),q,A,a,hA,ha,hU,c,bc,i,D,hAU,hf,?_⟩
  intro b
  obtain ⟨psi,hpsi⟩ := hfactor b
  let upper := FundamentalGroup.map (EndInclusionFactorization.localInclusion hU)
    (Set.inclusion hAU b)
  refine ⟨upper.comp psi,?_⟩
  rw [MonoidHom.comp_assoc,hpsi]
  ext g
  exact OriginalKernelImageDetection.map_comp_apply
    (EndInclusionFactorization.localInclusion hAU)
    (EndInclusionFactorization.localInclusion hU) b g

end RauzyN4.TerminalToOriginalSurfaceFactorization

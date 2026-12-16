import RauzyN4.FrozenOriginalCollarlessFactorGoal

/-! Explicit remaining hypothesis: TerminalCompletion. Every other geometric
object below, including the actual compact surface and both group arrows,
is produced for the original complete local side and original finite cells. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.TerminalSurfaceFactorGoal
open CompletionGluing CompletionBoundaryCharts CompletionBoundaryDecompositionGoal
open CompletionSurfaceFactorGoal GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
set_option autoImplicit false
set_option Elab.async false

def OriginalWindowSurfaceFactorization : Prop :=
  ∀ (central : Z4), IsA3 central → ∀ (inside : Bool) (p : stablePlane),
    p ∈ frontier (planeTranslate central) → ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
        ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane),
          (∀ d ∈ A, GlobalStops q d) ∧ a ∈ interior (carrier A) ∧
          ∃ hU : pathComponentIn (interior (carrier A)) a ⊆ side central inside ∩ Metric.ball p epsilon,
            ∃ c : Completion ↥(pathComponentIn (interior (carrier A)) a),
              ∃ bc : BoundaryCharts halfInterior c,
                ∃ (i : ComponentIndex c) (D : SurfaceNeighborhood c i),
                  ∃ hAU : side central inside ∩ Metric.ball p delta ⊆
                      pathComponentIn (interior (carrier A)) a,
                    ∃ hf : ∀ b : ↥(side central inside ∩ Metric.ball p delta),
                      c.inclusion (Set.inclusion hAU b) ∈ D.domain,
                      ∀ b : ↥(side central inside ∩ Metric.ball p delta),
                        ∃ psi : FundamentalGroup ↥(componentSet c i)
                            (surfaceLift D (EndInclusionFactorization.localInclusion hAU) hf b) →*
                            FundamentalGroup ↥(side central inside ∩ Metric.ball p epsilon)
                              (Set.inclusion (hAU.trans hU) b),
                          psi.comp (FundamentalGroup.map
                            (surfaceLift D (EndInclusionFactorization.localInclusion hAU) hf) b) =
                            FundamentalGroup.map (EndInclusionFactorization.localInclusion (hAU.trans hU)) b

def FrozenTerminalToSurfaceFactorGoal : Prop :=
  CapTreeCompletion.TerminalCompletion → OriginalWindowSurfaceFactorization

end RauzyN4.TerminalSurfaceFactorGoal

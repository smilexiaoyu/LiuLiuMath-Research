import RauzyN4.FrozenCompletionBoundaryDecompositionGoal

/-! Canonical ACTUAL boundary-component labels and cofinal separated neighborhoods.
The family of end labels and neighborhoods are outputs, not hypotheses. -/
noncomputable section
open Set Topology
namespace RauzyN4.CompletionBoundaryApproachGoal
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionBoundaryDecompositionGoal
set_option autoImplicit false
set_option Elab.async false

def FrozenBoundaryApproachGoal : Prop :=
  ∀ (E : Type) [MetricSpace E] (U : Set E) (p : E), p ∉ U →
    ∀ (c : Completion ↥U), BoundaryCharts halfInterior c →
    ∀ N : Set c.Carrier, IsOpen N → c.coreᶜ ⊆ N →
      ∃ V : ComponentIndex c → Set c.Carrier,
        (∀ i, IsOpen (V i) ∧ V i ⊆ N ∧ V i ∩ c.coreᶜ = componentImage c i) ∧
        Pairwise (fun i j => Disjoint (V i) (V j)) ∧
        c.coreᶜ ⊆ ⋃ i, V i ∧
        ∃ delta : ℝ, 0 < delta ∧
          ∀ (A : Set E) (hA : A ⊆ U ∩ Metric.ball p delta), IsConnected A →
            ∃! i : ComponentIndex c,
              ∀ x : ↥A, c.inclusion ⟨x.val,(hA x.property).1⟩ ∈ V i

end RauzyN4.CompletionBoundaryApproachGoal

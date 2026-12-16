import RauzyN4.TerminalForestCertified

/-! Independent target: compact-completion boundary escape and capture in one
of a disjoint family of OPEN end neighborhoods. A completion is an explicit
input; neither its existence nor a collar is asserted by this target. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.CompletionEndGoal
open CompletionGluing
set_option autoImplicit false
set_option Elab.async false

def BoundaryEscapeGoal : Prop :=
  ∀ (E : Type) [MetricSpace E] (U : Set E) (p : E), p ∉ U →
  ∀ (c : Completion ↥U) (V : Set c.Carrier), IsOpen V → c.coreᶜ ⊆ V →
  ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ↥U, x.val ∈ Metric.ball p δ → c.inclusion x ∈ V

def SingleEndCaptureGoal : Prop :=
  ∀ (E : Type) [MetricSpace E] (U : Set E) (p : E), p ∉ U →
  ∀ (c : Completion ↥U) (ι : Type) (V : ι → Set c.Carrier),
    (∀ i, IsOpen (V i)) → Pairwise (fun i j => Disjoint (V i) (V j)) →
    c.coreᶜ ⊆ ⋃ i, V i →
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (A : Set E) (hA : A ⊆ U ∩ Metric.ball p δ), IsConnected A →
      ∃ i : ι, ∀ x : ↥A,
        c.inclusion ⟨x.val, (hA x.property).1⟩ ∈ V i

def FrozenCompletionEndGoal : Prop := BoundaryEscapeGoal ∧ SingleEndCaptureGoal
end RauzyN4.CompletionEndGoal

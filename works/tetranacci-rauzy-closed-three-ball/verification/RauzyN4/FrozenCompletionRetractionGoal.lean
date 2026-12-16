import RauzyN4.FrozenCompletionInwardGoal

/-! A second geometric target: retraction and controlled homotopy to the
LITERAL added boundary, internally produced from C0 charts. This is not an
assumed collar and does not assert a product homeomorphism. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
namespace RauzyN4.CompletionRetractionGoal
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
set_option autoImplicit false
set_option Elab.async false

def FrozenBoundaryRetractionGoal : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (c : Completion X),
    BoundaryCharts halfInterior c →
    ∀ N : Set c.Carrier, IsOpen N → c.coreᶜ ⊆ N →
      ∃ W : Set c.Carrier, IsOpen W ∧ c.coreᶜ ⊆ W ∧
        ∃ hWN : W ⊆ N, ∃ r : C(↥W,ActualBoundary c),
          (∀ (b : ActualBoundary c) (hb : b.val ∈ W), r ⟨b.val,hb⟩ = b) ∧
          ∃ H : C(unitInterval × ↥W,↥N),
            (∀ x : ↥W, (H (0,x)).val = x.val) ∧
            (∀ x : ↥W, (H (1,x)).val = (r x).val) ∧
            (∀ (t : unitInterval) (b : ActualBoundary c) (hb : b.val ∈ W),
              (H (t,⟨b.val,hb⟩)).val = b.val)

end RauzyN4.CompletionRetractionGoal

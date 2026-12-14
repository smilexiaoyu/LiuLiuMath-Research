/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The actual deck-action cylinder obstruction in complex L².  The only input
about the cylinder is positivity and disjointness of its deck translates.
-/
import ActualL2Dynamics

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace LiuLiuMath.Pisot79.SpectralBridge

section Deck

variable {G X : Type*} [Group G] [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]

def deckSet (g : G) (D : Set X) : Set X := (fun x => g⁻¹ • x) ⁻¹' D

theorem deckSet_measurable (g : G) {D : Set X} (hD : MeasurableSet D) :
    MeasurableSet (deckSet g D) := hD.preimage (measurable_const_smul g⁻¹)

@[simp] theorem deckSet_one (D : Set X) : deckSet (1 : G) D = D := by
  ext x
  simp [deckSet]

theorem deckSet_measure (g : G) {D : Set X} (hD : MeasurableSet D) :
    μ (deckSet g D) = μ D :=
  (measurePreserving_smul g⁻¹ μ).measure_preimage hD.nullMeasurableSet

/-- Actual unitary composition by the inverse deck transformation. -/
def deckKoopman (g : G) : L2C μ →L[ℂ] L2C μ :=
  pullback (fun x : X => g⁻¹ • x) (measurePreserving_smul g⁻¹ μ)

theorem deckKoopman_mul (g h : G) :
    (deckKoopman μ g).comp (deckKoopman μ h) = deckKoopman μ (g * h) := by
  unfold deckKoopman
  rw [← pullback_comp]
  apply pullback_congr
  funext x
  simp [mul_smul]

theorem deckKoopman_indicator (g : G) (D : Set X) (hD : MeasurableSet D) :
    deckKoopman μ g (oneIndicator μ D hD) =
      oneIndicator μ (deckSet g D) (deckSet_measurable g hD) := rfl

theorem indicators_ne_of_disjoint {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hdis : Disjoint s t) (hpos : μ s ≠ 0) :
    oneIndicator μ s hs ≠ oneIndicator μ t ht := by
  intro h
  have hsets : s =ᵐ[μ] t :=
    (indicatorConstLp_inj hs (measure_ne_top μ s) ht (measure_ne_top μ t)
      (one_ne_zero : (1 : ℂ) ≠ 0)).1 h
  have hempty : s =ᵐ[μ] (∅ : Set X) := hsets.mono fun x hx => by
    constructor
    · intro hxs
      exact (Set.disjoint_left.mp hdis hxs (hx.mp hxs)).elim
    · intro hxempty
      exact hxempty.elim
  exact hpos ((measure_congr hempty).trans measure_empty)

variable [AddAction ℝ X] [MeasurableConstVAdd ℝ X] [VAddInvariantMeasure ℝ X μ]

theorem deckKoopman_intertwines
    (hcomm : ∀ (g : G) (t : ℝ) (x : X), g • (t +ᵥ x) = t +ᵥ (g • x))
    (g : G) (t : ℝ) :
    (actionKoopman μ t).comp (deckKoopman μ g) =
      (deckKoopman μ g).comp (actionKoopman μ t) := by
  unfold actionKoopman deckKoopman
  rw [← pullback_comp, ← pullback_comp]
  apply pullback_congr
  funext x
  exact hcomm g⁻¹ t x

end Deck

section ErgodicDeck

variable {G X : Type*} [Group G] [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
  [AddAction ℝ X] [MeasurableConstVAdd ℝ X] [ErgodicVAdd ℝ X μ]

/-- Positivity and two distinct, disjoint deck translates produce a specific
actual L² vector outside the closed span of real-flow joint eigenvectors. -/
theorem deck_cylinder_not_mem_eigenvector_closure
    (hcomm : ∀ (g : G) (t : ℝ) (x : X), g • (t +ᵥ x) = t +ᵥ (g • x))
    (a b : G) (D : Set X) (hD : MeasurableSet D) (hpos : μ D ≠ 0)
    (hdis : Disjoint (deckSet (a * b) D) (deckSet (b * a) D)) :
    oneIndicator μ D hD ∉
      closure (Submodule.span ℂ (Spectral.JointEigenvectors
        (actionKoopman (H := ℝ) μ)) : Set (L2C μ)) := by
  apply Spectral.actual_L2_vector_not_mem_eigenvector_closure μ
    (deckKoopman μ a) (deckKoopman μ b)
    (deckKoopman_intertwines μ hcomm a) (deckKoopman_intertwines μ hcomm b)
  intro heq
  have hab : deckKoopman μ a (deckKoopman μ b (oneIndicator μ D hD)) =
      oneIndicator μ (deckSet (a * b) D) (deckSet_measurable (a * b) hD) := by
    change ((deckKoopman μ a).comp (deckKoopman μ b)) (oneIndicator μ D hD) = _
    rw [deckKoopman_mul, deckKoopman_indicator]
  have hba : deckKoopman μ b (deckKoopman μ a (oneIndicator μ D hD)) =
      oneIndicator μ (deckSet (b * a) D) (deckSet_measurable (b * a) hD) := by
    change ((deckKoopman μ b).comp (deckKoopman μ a)) (oneIndicator μ D hD) = _
    rw [deckKoopman_mul, deckKoopman_indicator]
  rw [hab, hba] at heq
  exact indicators_ne_of_disjoint μ (deckSet_measurable (a * b) hD)
    (deckSet_measurable (b * a) hD) hdis
    (by rwa [deckSet_measure μ (a * b) hD]) heq

end ErgodicDeck

end LiuLiuMath.Pisot79.SpectralBridge

/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

A complete probability-space spectral bridge for a diagonal-cover cylinder.
Every Hilbert-space object below is actual complex L².  The assumptions are
the measurable geometric data of the two spaces, their actions, the quotient
map, and the local cylinder.  The non-pure-point conclusion is proved.
-/
import ActualCylinder
import DeckObstruction
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Circle

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace LiuLiuMath.Pisot79.SpectralBridge

section CharacterEigenvectors

variable {H Ω : Type*} [AddGroup H] [TopologicalSpace H] [MeasurableSpace Ω]
  (ν : Measure Ω) [AddAction H Ω] [MeasurableConstVAdd H Ω]
  [VAddInvariantMeasure H Ω ν]

/-- The nonzero eigenfunctions for genuine continuous circle-valued characters
of the actual translation action on complex L². -/
def CharacterEigenvectors : Set (L2C ν) :=
  {f | f ≠ 0 ∧ ∃ χ : AddChar H Circle, Continuous χ ∧
    ∀ t : H, actionKoopman ν t f = (χ t : ℂ) • f}

theorem characterEigenvectors_subset_jointEigenvectors :
    CharacterEigenvectors (H := H) ν ⊆
      Spectral.JointEigenvectors (actionKoopman (H := H) ν) := by
  rintro f ⟨hf, χ, _, he⟩
  exact ⟨hf, (fun t => (χ t : ℂ)), (fun t => (χ t).coe_ne_zero), he⟩

end CharacterEigenvectors

section MainBridge

variable {G X Ω : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
  [AddAction ℝ X] [MeasurableConstVAdd ℝ X] [ErgodicVAdd ℝ X μ]
  [AddAction (ℝ × ℝ) Ω] [MeasurableConstVAdd (ℝ × ℝ) Ω]
  [VAddInvariantMeasure (ℝ × ℝ) Ω ν]

/-- A geometric cylinder on an actual R² factor is outside its closed joint
point-spectrum subspace, because its partial inner product is a deck cylinder
on which two symmetries fail to commute.  No spectral obstruction is assumed. -/
theorem diagonal_cylinder_not_mem_jointEigenvector_closure
    (hcomm : ∀ (g : G) (t : ℝ) (x : X), g • (t +ᵥ x) = t +ᵥ (g • x))
    (a b : G) (D : Set X) (hD : MeasurableSet D) (hpos : μ D ≠ 0)
    (hdis : Disjoint (deckSet (a * b) D) (deckSet (b * a) D))
    (q : X × X → Ω) (hq : MeasurePreserving q (μ.prod μ) ν)
    (hequiv : ∀ (t : ℝ) (x y : X), q (t +ᵥ x, y) = (t, (0 : ℝ)) +ᵥ q (x, y))
    (E : Set Ω) (hE : MeasurableSet E)
    (hselect : ∀ x y, y ∈ D → (q (x, y) ∈ E ↔ x ∈ D)) :
    oneIndicator ν E hE ∉
      closure (Submodule.span ℂ (Spectral.JointEigenvectors
        (actionKoopman (H := ℝ × ℝ) ν)) : Set (L2C ν)) := by
  intro hF
  have hL := Spectral.intertwiner_maps_eigenvector_closure
    (actionKoopman (H := ℝ × ℝ) ν) (actionKoopman (H := ℝ) μ)
    (fun t : ℝ => (t, (0 : ℝ))) (quotientPartial μ ν q hq D hD)
    (quotientPartial_intertwines μ ν q hq hequiv D hD) hF
  change partialInner μ μ D hD (pullback q hq (oneIndicator ν E hE)) ∈ _ at hL
  rw [partialInner_quotient_cylinder μ ν q hq D hD E hE hselect] at hL
  let P : Submodule ℂ (L2C μ) :=
    (Submodule.span ℂ (Spectral.JointEigenvectors
      (actionKoopman (H := ℝ) μ))).topologicalClosure
  change (μ.real D : ℂ) • oneIndicator μ D hD ∈ P at hL
  have hc : (μ.real D : ℂ) ≠ 0 := by
    intro hz
    exact (ENNReal.toReal_ne_zero.mpr ⟨hpos, measure_ne_top μ D⟩)
      (Complex.ofReal_eq_zero.mp hz)
  have hDmem := P.smul_mem (μ.real D : ℂ)⁻¹ hL
  have hDmem' : oneIndicator μ D hD ∈ P := by
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hDmem
  exact deck_cylinder_not_mem_eigenvector_closure μ hcomm a b D hD hpos hdis hDmem'

/-- The same explicit cylinder lies outside the closed span of the genuine
continuous R²-character eigenfunctions in actual complex L². -/
theorem diagonal_cylinder_not_mem_character_closure
    (hcomm : ∀ (g : G) (t : ℝ) (x : X), g • (t +ᵥ x) = t +ᵥ (g • x))
    (a b : G) (D : Set X) (hD : MeasurableSet D) (hpos : μ D ≠ 0)
    (hdis : Disjoint (deckSet (a * b) D) (deckSet (b * a) D))
    (q : X × X → Ω) (hq : MeasurePreserving q (μ.prod μ) ν)
    (hequiv : ∀ (t : ℝ) (x y : X), q (t +ᵥ x, y) = (t, (0 : ℝ)) +ᵥ q (x, y))
    (E : Set Ω) (hE : MeasurableSet E)
    (hselect : ∀ x y, y ∈ D → (q (x, y) ∈ E ↔ x ∈ D)) :
    oneIndicator ν E hE ∉
      closure (Submodule.span ℂ (CharacterEigenvectors (H := ℝ × ℝ) ν) : Set (L2C ν)) := by
  intro hF
  apply diagonal_cylinder_not_mem_jointEigenvector_closure μ ν hcomm a b D hD hpos hdis
    q hq hequiv E hE hselect
  exact closure_mono (Submodule.span_mono
    (characterEigenvectors_subset_jointEigenvectors ν)) hF

/-- Pure discrete spectrum fails for the actual complex L² translation
representation, with an explicit local indicator witnessing the failure. -/
theorem diagonal_character_eigenvectors_not_dense
    (hcomm : ∀ (g : G) (t : ℝ) (x : X), g • (t +ᵥ x) = t +ᵥ (g • x))
    (a b : G) (D : Set X) (hD : MeasurableSet D) (hpos : μ D ≠ 0)
    (hdis : Disjoint (deckSet (a * b) D) (deckSet (b * a) D))
    (q : X × X → Ω) (hq : MeasurePreserving q (μ.prod μ) ν)
    (hequiv : ∀ (t : ℝ) (x y : X), q (t +ᵥ x, y) = (t, (0 : ℝ)) +ᵥ q (x, y))
    (E : Set Ω) (hE : MeasurableSet E)
    (hselect : ∀ x y, y ∈ D → (q (x, y) ∈ E ↔ x ∈ D)) :
    ¬ Dense (Submodule.span ℂ (CharacterEigenvectors (H := ℝ × ℝ) ν) : Set (L2C ν)) := by
  intro hdense
  apply diagonal_cylinder_not_mem_character_closure μ ν hcomm a b D hD hpos hdis
    q hq hequiv E hE hselect
  rw [hdense.closure_eq]
  trivial

end MainBridge

end LiuLiuMath.Pisot79.SpectralBridge

#print axioms LiuLiuMath.Pisot79.SpectralBridge.partialInner_quotient_cylinder
#print axioms LiuLiuMath.Pisot79.SpectralBridge.deck_cylinder_not_mem_eigenvector_closure
#print axioms LiuLiuMath.Pisot79.SpectralBridge.diagonal_cylinder_not_mem_character_closure
#print axioms LiuLiuMath.Pisot79.SpectralBridge.diagonal_character_eigenvectors_not_dense

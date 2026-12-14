/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Spectral obstruction on the actual standard diagonal orbit quotient.  In
particular the quotient probability, its invariant action, its measurable
cylinder and the product-to-quotient L² pullback are constructed, not inputs.
-/
import DiagonalQuotient
import PartialInnerIntegral

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace LiuLiuMath.Pisot79.SpectralBridge

variable {G X : Type*} [Group G] [Finite G] [MeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]
  [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
  [AddAction ℝ X] [MeasurableConstVAdd ℝ X] [ErgodicVAdd ℝ X μ]
  [DeckFlowCommutes G X]

/-- The literal image of D × D in the standard diagonal quotient has an
indicator outside the continuous R²-character eigenfunction closure. -/
theorem orbit_quotient_cylinder_not_mem_character_closure
    (a b : G) (hab : a * b ≠ b * a)
    (D : Set X) (hD : MeasurableSet D) (hpos : μ D ≠ 0)
    (hdis : ∀ (g h : G), g ≠ h → Disjoint (deckSet g D) (deckSet h D)) :
    oneIndicator (diagonalMeasure G μ) (diagonalCylinder G D)
      (diagonalCylinder_measurable hD) ∉
      closure (Submodule.span ℂ (CharacterEigenvectors (H := ℝ × ℝ)
        (diagonalMeasure G μ)) : Set (L2C (diagonalMeasure G μ))) := by
  exact diagonal_cylinder_not_mem_character_closure μ (diagonalMeasure G μ)
    DeckFlowCommutes.commute a b D hD hpos (hdis (a * b) (b * a) hab)
    (diagonalProjection G X) (diagonalProjection_preserving G μ)
    diagonalProjection_horizontal (diagonalCylinder G D)
    (diagonalCylinder_measurable hD) (diagonalCylinder_select D hdis)

/-- Actual complex L² of the diagonal quotient does not have pure discrete
real R²-translation spectrum.  The probability and all L² maps are concrete. -/
theorem orbit_quotient_character_eigenvectors_not_dense
    (a b : G) (hab : a * b ≠ b * a)
    (D : Set X) (hD : MeasurableSet D) (hpos : μ D ≠ 0)
    (hdis : ∀ (g h : G), g ≠ h → Disjoint (deckSet g D) (deckSet h D)) :
    ¬ Dense (Submodule.span ℂ (CharacterEigenvectors (H := ℝ × ℝ)
      (diagonalMeasure G μ)) : Set (L2C (diagonalMeasure G μ))) := by
  intro hdense
  apply orbit_quotient_cylinder_not_mem_character_closure μ a b hab D hD hpos hdis
  rw [hdense.closure_eq]
  trivial

end LiuLiuMath.Pisot79.SpectralBridge

#print axioms LiuLiuMath.Pisot79.SpectralBridge.orbit_quotient_cylinder_not_mem_character_closure
#print axioms LiuLiuMath.Pisot79.SpectralBridge.orbit_quotient_character_eigenvectors_not_dense

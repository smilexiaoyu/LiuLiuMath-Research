/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Transfer of the concrete native cylinder obstruction through an actual
measurable conjugacy.  The transported probability and the product-to-hull
map are constructed, so the result applies to the literal rectangle hull
once its physical homeomorphism has been proved.
-/
import NativeCylinderSpectrum
import MeasureTransport

noncomputable section

open Set MeasureTheory Topology
open LiuLiuMath.Pisot79.SpectralBridge

namespace Pisot79.Native

variable {Ω : Type*} [MeasurableSpace Ω]

def conjugateMeasure (e : Ω ≃ᵐ OmegaQ) (μ : Measure X) : Measure Ω :=
  inverseTransportMeasure e (quotientMeasure μ)

instance (e : Ω ≃ᵐ OmegaQ) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (conjugateMeasure e μ) :=
  inverseTransportMeasure_probability e (quotientMeasure μ)

def conjugateQuotientMap (e : Ω ≃ᵐ OmegaQ) : X × X → Ω :=
  e.symm ∘ quotientMap

def conjugateCylinder (e : Ω ≃ᵐ OmegaQ) : Set Ω :=
  e ⁻¹' centralQuotientCylinder

theorem conjugateCylinder_measurable (e : Ω ≃ᵐ OmegaQ) :
    MeasurableSet (conjugateCylinder e) :=
  e.measurable centralQuotientCylinder_measurable

theorem conjugateQuotientMap_preserving (e : Ω ≃ᵐ OmegaQ) (μ : Measure X) :
    MeasurePreserving (conjugateQuotientMap e) (μ.prod μ) (conjugateMeasure e μ) :=
  (inverseTransport_inverse_preserving e (quotientMeasure μ)).comp
    (quotientMap_preserving μ)

variable [AddAction (ℝ × ℝ) Ω] [MeasurableConstVAdd (ℝ × ℝ) Ω]

theorem conjugateQuotientMap_horizontal (e : Ω ≃ᵐ OmegaQ)
    (hequiv : ∀ (t : ℝ × ℝ) (z : Ω), e (t +ᵥ z) = t +ᵥ e z)
    (t : ℝ) (x y : X) :
    conjugateQuotientMap e (t +ᵥ x, y) =
      (t, (0 : ℝ)) +ᵥ conjugateQuotientMap e (x, y) := by
  apply e.injective
  simp only [conjugateQuotientMap, Function.comp_apply, e.apply_symm_apply,
    hequiv, quotientMap_horizontal]

theorem conjugate_cylinder_not_mem_character_closure
    (e : Ω ≃ᵐ OmegaQ) (μ : Measure X) [IsProbabilityMeasure μ]
    [VAddInvariantMeasure ℝ X μ] (hunique : UniqueFlowProbability μ)
    (hequiv : ∀ (t : ℝ × ℝ) (z : Ω), e (t +ᵥ z) = t +ᵥ e z) :
    letI : VAddInvariantMeasure (ℝ × ℝ) Ω (conjugateMeasure e μ) :=
      inverseTransport_invariant e (quotientMeasure μ) hequiv
    oneIndicator (conjugateMeasure e μ) (conjugateCylinder e)
      (conjugateCylinder_measurable e) ∉
      closure (Submodule.span ℂ (CharacterEigenvectors (H := ℝ × ℝ)
        (conjugateMeasure e μ)) : Set (L2C (conjugateMeasure e μ))) := by
  letI : VAddInvariantMeasure (ℝ × ℝ) Ω (conjugateMeasure e μ) :=
    inverseTransport_invariant e (quotientMeasure μ) hequiv
  letI : ErgodicVAdd ℝ X μ := unique_probability_ergodic μ hunique
  letI : SMulInvariantMeasure Rule.G X μ :=
    unique_probability_deck_invariant μ hunique deck_flow
  apply diagonal_cylinder_not_mem_character_closure μ (conjugateMeasure e μ)
    deck_flow Rule.a Rule.b centralD centralD_isOpen.measurableSet
    (centralD_positive μ)
    (centralD_deckSet_disjoint (Rule.a * Rule.b) (Rule.b * Rule.a) Rule.a_b_noncommute)
    (conjugateQuotientMap e) (conjugateQuotientMap_preserving e μ)
    (conjugateQuotientMap_horizontal e hequiv)
    (conjugateCylinder e) (conjugateCylinder_measurable e)
  intro x y hy
  change e (e.symm (quotientMap (x, y))) ∈ centralQuotientCylinder ↔ x ∈ centralD
  rw [e.apply_symm_apply]
  exact diagonalCylinder_select centralD centralD_deckSet_disjoint x y hy

theorem conjugate_character_eigenvectors_not_dense
    (e : Ω ≃ᵐ OmegaQ) (μ : Measure X) [IsProbabilityMeasure μ]
    [VAddInvariantMeasure ℝ X μ] (hunique : UniqueFlowProbability μ)
    (hequiv : ∀ (t : ℝ × ℝ) (z : Ω), e (t +ᵥ z) = t +ᵥ e z) :
    letI : VAddInvariantMeasure (ℝ × ℝ) Ω (conjugateMeasure e μ) :=
      inverseTransport_invariant e (quotientMeasure μ) hequiv
    ¬ Dense (Submodule.span ℂ (CharacterEigenvectors (H := ℝ × ℝ)
      (conjugateMeasure e μ)) : Set (L2C (conjugateMeasure e μ))) := by
  letI : VAddInvariantMeasure (ℝ × ℝ) Ω (conjugateMeasure e μ) :=
    inverseTransport_invariant e (quotientMeasure μ) hequiv
  intro hdense
  apply conjugate_cylinder_not_mem_character_closure e μ hunique hequiv
  rw [hdense.closure_eq]
  trivial

end Pisot79.Native

#print axioms Pisot79.Native.conjugate_cylinder_not_mem_character_closure
#print axioms Pisot79.Native.conjugate_character_eigenvectors_not_dense

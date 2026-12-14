/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Inverse-homeomorphism transport is implemented first for genuine measurable
equivalences.  Both measure-preserving maps and invariant/unique probability
statements are proved, with no spectral assumptions.
-/
import UniqueMeasureSymmetry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section

open Set Function MeasureTheory

namespace LiuLiuMath.Pisot79.SpectralBridge

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Transport the probability on the target back along an actual equivalence. -/
def inverseTransportMeasure (e : Y ≃ᵐ X) (μ : Measure X) : Measure Y :=
  μ.map e.symm

instance inverseTransportMeasure_probability (e : Y ≃ᵐ X) (μ : Measure X)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (inverseTransportMeasure e μ) := by
  unfold inverseTransportMeasure
  infer_instance

theorem inverseTransport_inverse_preserving (e : Y ≃ᵐ X) (μ : Measure X) :
    MeasurePreserving e.symm μ (inverseTransportMeasure e μ) :=
  ⟨e.symm.measurable, rfl⟩

theorem inverseTransport_forward_preserving (e : Y ≃ᵐ X) (μ : Measure X) :
    MeasurePreserving e (inverseTransportMeasure e μ) μ :=
  (inverseTransport_inverse_preserving e μ).symm e.symm

section Action

variable {H : Type*} [AddGroup H] [AddAction H X] [AddAction H Y]
  [MeasurableConstVAdd H X] [MeasurableConstVAdd H Y]

theorem inverseTransport_action_preserving (e : Y ≃ᵐ X) (μ : Measure X)
    [VAddInvariantMeasure H X μ]
    (hequiv : ∀ (t : H) (y : Y), e (t +ᵥ y) = t +ᵥ e y) (t : H) :
    MeasurePreserving (fun y : Y => t +ᵥ y)
      (inverseTransportMeasure e μ) (inverseTransportMeasure e μ) := by
  have hi := (inverseTransport_inverse_preserving e μ).comp
    ((measurePreserving_vadd t μ).comp (inverseTransport_forward_preserving e μ))
  have hfun : e.symm ∘ ((fun x : X => t +ᵥ x) ∘ e) = (fun y : Y => t +ᵥ y) := by
    funext y
    change e.symm (t +ᵥ e y) = t +ᵥ y
    rw [← hequiv, e.symm_apply_apply]
  rwa [hfun] at hi

theorem inverseTransport_invariant (e : Y ≃ᵐ X) (μ : Measure X)
    [VAddInvariantMeasure H X μ]
    (hequiv : ∀ (t : H) (y : Y), e (t +ᵥ y) = t +ᵥ e y) :
    VAddInvariantMeasure H Y (inverseTransportMeasure e μ) where
  measure_preimage_vadd t s hs :=
    (inverseTransport_action_preserving e μ hequiv t).measure_preimage hs.nullMeasurableSet

end Action

section Unique

variable [AddAction ℝ X] [AddAction ℝ Y]
  [MeasurableConstVAdd ℝ X] [MeasurableConstVAdd ℝ Y]

theorem inverseTransport_unique (e : Y ≃ᵐ X) (μ : Measure X)
    (hunique : UniqueFlowProbability μ)
    (hequiv : ∀ (t : ℝ) (y : Y), e (t +ᵥ y) = t +ᵥ e y) :
    UniqueFlowProbability (inverseTransportMeasure e μ) := by
  intro ν hprob hinv
  letI : IsProbabilityMeasure ν := hprob
  have hi : ∀ t : ℝ, MeasurePreserving (fun x : X => t +ᵥ x) (ν.map e) (ν.map e) := by
    intro t
    refine ⟨measurable_const_vadd t, ?_⟩
    rw [Measure.map_map (measurable_const_vadd t) e.measurable]
    have hfun : (fun x : X => t +ᵥ x) ∘ e = e ∘ (fun y : Y => t +ᵥ y) := by
      funext y
      exact (hequiv t y).symm
    rw [hfun, ← Measure.map_map e.measurable (measurable_const_vadd t), (hinv t).map_eq]
  have heq : ν.map e = μ := hunique _ inferInstance hi
  calc
    ν = (ν.map e).map e.symm := by
      rw [Measure.map_map e.symm.measurable e.measurable,
        e.symm_comp_self, Measure.map_id]
    _ = inverseTransportMeasure e μ := by rw [heq]; rfl

end Unique

end LiuLiuMath.Pisot79.SpectralBridge

#print axioms LiuLiuMath.Pisot79.SpectralBridge.inverseTransport_forward_preserving
#print axioms LiuLiuMath.Pisot79.SpectralBridge.inverseTransport_invariant
#print axioms LiuLiuMath.Pisot79.SpectralBridge.inverseTransport_unique

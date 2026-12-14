/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Independent real translations on a square of a uniquely ergodic real
system have exactly the product invariant probability.  The proof uses
finite restrictions to measurable rectangles, not diagonal ergodicity.
-/
import UniqueMeasureSymmetry
import DiagonalQuotient
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Function
open scoped ENNReal

namespace LiuLiuMath.Pisot79.SpectralBridge

section Map

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem preserving_map_of_semiconj (η : Measure X) (f : X → Y)
    (hf : Measurable f) (a : X → X) (b : Y → Y)
    (ha : MeasurePreserving a η η) (hb : Measurable b)
    (he : b ∘ f = f ∘ a) :
    MeasurePreserving b (η.map f) (η.map f) := by
  refine ⟨hb, ?_⟩
  rw [Measure.map_map hb hf, he, ← Measure.map_map hf ha.measurable, ha.map_eq]

end Map

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X]
  [MeasurableConstVAdd ℝ X]
  (μ : Measure X) [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-- Unique invariant probability also determines every finite invariant
measure, with its total mass as scalar. -/
theorem finite_invariant_eq_mass_smul (hunique : UniqueFlowProbability μ)
    (ρ : Measure X) [IsFiniteMeasure ρ]
    (hinv : ∀ t : ℝ, MeasurePreserving (fun x : X => t +ᵥ x) ρ ρ) :
    ρ = (ρ univ) • μ := by
  by_cases hzero : ρ univ = 0
  · have hz : ρ = 0 := by
      ext s hs
      change ρ s = 0
      exact measure_mono_null (subset_univ s) hzero
    rw [hzero, zero_smul]
    exact hz
  · let κ : Measure X := (ρ univ)⁻¹ • ρ
    have hκ : IsProbabilityMeasure κ := by
      refine ⟨?_⟩
      change ((ρ univ)⁻¹ • ρ) univ = 1
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hzero (measure_ne_top ρ univ)
    have he : κ = μ := hunique κ hκ (fun t => (hinv t).smul_measure (ρ univ)⁻¹)
    have h := congrArg (fun η : Measure X => (ρ univ) • η) he
    simpa only [κ, smul_smul, ENNReal.mul_inv_cancel hzero (measure_ne_top ρ univ),
      one_smul] using h

theorem square_second_marginal (hunique : UniqueFlowProbability μ)
    (η : Measure (X × X)) [IsProbabilityMeasure η]
    (hinv : ∀ t : ℝ × ℝ,
      MeasurePreserving (productTranslate (X := X) t) η η) :
    η.map Prod.snd = μ := by
  apply hunique _ inferInstance
  intro t
  apply preserving_map_of_semiconj η Prod.snd measurable_snd
    (productTranslate (X := X) (0, t)) (fun x : X => t +ᵥ x)
    (hinv (0, t)) (measurable_const_vadd t)
  rfl

/-- A vertical measurable restriction retains horizontal invariance. -/
theorem square_restricted_marginal_invariant
    (η : Measure (X × X))
    (hinv : ∀ t : ℝ × ℝ,
      MeasurePreserving (productTranslate (X := X) t) η η)
    {B : Set X} (hB : MeasurableSet B) (t : ℝ) :
    MeasurePreserving (fun x : X => t +ᵥ x)
      ((η.restrict (univ ×ˢ B)).map Prod.fst)
      ((η.restrict (univ ×ˢ B)).map Prod.fst) := by
  have hpre : productTranslate (X := X) (t, 0) ⁻¹' (univ ×ˢ B) = univ ×ˢ B := by
    ext p
    simp [productTranslate]
  have hr : MeasurePreserving (productTranslate (X := X) (t, 0))
      (η.restrict (univ ×ˢ B)) (η.restrict (univ ×ˢ B)) := by
    simpa only [hpre] using (hinv (t, 0)).restrict_preimage (MeasurableSet.univ.prod hB)
  apply preserving_map_of_semiconj _ Prod.fst measurable_fst
    (productTranslate (X := X) (t, 0)) (fun x : X => t +ᵥ x)
    hr (measurable_const_vadd t)
  rfl

theorem restricted_marginal_apply (η : Measure (X × X))
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((η.restrict (univ ×ˢ B)).map Prod.fst) A = η (A ×ˢ B) := by
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply' (MeasurableSet.univ.prod hB)]
  congr 1
  ext p
  simp

theorem restricted_marginal_mass (η : Measure (X × X))
    {B : Set X} (hB : MeasurableSet B) :
    ((η.restrict (univ ×ˢ B)).map Prod.fst) univ = (η.map Prod.snd) B := by
  rw [restricted_marginal_apply η MeasurableSet.univ hB,
    Measure.map_apply measurable_snd hB]
  congr 1
  ext p
  simp

/-- The invariant probability of the independent two-parameter action is
uniquely the product measure. -/
theorem independent_product_unique (hunique : UniqueFlowProbability μ)
    (η : Measure (X × X)) [IsProbabilityMeasure η]
    (hinv : ∀ t : ℝ × ℝ,
      MeasurePreserving (productTranslate (X := X) t) η η) :
    η = μ.prod μ := by
  have hmarg := square_second_marginal μ hunique η hinv
  apply Measure.ext_prod
  intro A B hA hB
  let ρ := (η.restrict (univ ×ˢ B)).map Prod.fst
  have he := finite_invariant_eq_mass_smul μ hunique ρ
    (square_restricted_marginal_invariant η hinv hB)
  have hmass : ρ univ = μ B := by
    rw [restricted_marginal_mass η hB, hmarg]
  have hrect := congrArg (fun η : Measure X => η A) he
  rw [smul_apply, smul_eq_mul, hmass] at hrect
  rw [Measure.prod_prod]
  rw [← restricted_marginal_apply η hA hB]
  exact hrect.trans (mul_comm _ _)

#print axioms finite_invariant_eq_mass_smul
#print axioms independent_product_unique

end LiuLiuMath.Pisot79.SpectralBridge

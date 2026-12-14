/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Unique invariant probabilities descend through a genuine finite orbit
quotient.  The invariant lift is constructed from the continuous orbit
average and the compact Riesz--Markov theorem; no measurable section or
amenability hypothesis is hidden in the construction.
-/
import FiniteOrbitNorm
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular
import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
import Mathlib.Topology.Metrizable.Urysohn

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Function Topology
open scoped BigOperators

namespace Pisot79.CechBridge.OrbitQuotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {G : Type*} [Group G] [Fintype G] [MulAction G X]
  (q : OrbitQuotient G (X := X) (Y := Y))

def average : C(X, ℝ) →ₗ[ℝ] C(Y, ℝ) where
  toFun f := (Fintype.card G : ℝ)⁻¹ • q.norm f
  map_add' f g := by
    change (Fintype.card G : ℝ)⁻¹ • q.norm (f + g) = _
    rw [show q.norm (f + g) = q.norm f + q.norm g from (q.normHom).map_add f g]
    exact smul_add _ _ _
  map_smul' r f := by
    ext y
    obtain ⟨x, rfl⟩ := q.isQuotientMap.surjective y
    simp only [ContinuousMap.smul_apply, smul_eq_mul, q.norm_map,
      ← Finset.mul_sum, RingHom.id_apply]
    ring

theorem average_map (f : C(X, ℝ)) (x : X) :
    q.average f (q.map x) = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, f (g • x) := by
  simp [average, q.norm_map]

include q in
theorem card_cast_ne_zero : (Fintype.card G : ℝ) ≠ 0 := by
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)

theorem average_one : q.average 1 = 1 := by
  ext y
  obtain ⟨x, rfl⟩ := q.isQuotientMap.surjective y
  rw [q.average_map]
  simp [q.card_cast_ne_zero]

theorem average_nonneg {f : C(X, ℝ)} (hf : 0 ≤ f) : 0 ≤ q.average f := by
  intro y
  obtain ⟨x, rfl⟩ := q.isQuotientMap.surjective y
  change 0 ≤ q.average f (q.map x)
  rw [q.average_map]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun g _ => hf (g • x))

theorem average_pull (f : C(Y, ℝ)) : q.average (f.comp q.map) = f := by
  ext y
  obtain ⟨x, rfl⟩ := q.isQuotientMap.surjective y
  rw [q.average_map]
  simp only [ContinuousMap.comp_apply, q.quotient_smul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ q.card_cast_ne_zero, one_mul]

theorem average_equivariant (T : X ≃ₜ X) (U : Y ≃ₜ Y)
    (hT : ∀ (g : G) (x : X), T (g • x) = g • T x)
    (hq : ∀ x, q.map (T x) = U (q.map x)) (f : C(X, ℝ)) :
    q.average (f.comp ⟨T, T.continuous⟩) =
      (q.average f).comp ⟨U, U.continuous⟩ := by
  ext y
  obtain ⟨x, rfl⟩ := q.isQuotientMap.surjective y
  change q.average (f.comp ⟨T, T.continuous⟩) (q.map x) = q.average f (U (q.map x))
  rw [← hq, q.average_map, q.average_map]
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  change f (T (g • x)) = f (g • T x)
  rw [hT]

section Measures

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

def averageIntegral (ν : Measure Y) [IsProbabilityMeasure ν] : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ y, q.average f y ∂ν
  map_add' f g := by
    rw [map_add]
    exact integral_add
      ((q.average f).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((q.average g).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  map_smul' r f := by
    rw [map_smul]
    exact integral_smul r _

theorem averageIntegral_one (ν : Measure Y) [IsProbabilityMeasure ν] :
    q.averageIntegral ν 1 = 1 := by
  change (∫ y, q.average 1 y ∂ν) = 1
  rw [q.average_one]
  simp

theorem averageIntegral_nonneg (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ q.averageIntegral ν f :=
  integral_nonneg (q.average_nonneg hf)

/-- A real probability on a finite quotient has a canonical uniform lift
at the level of all continuous test integrals. -/
theorem exists_probability_lift (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∃ η : Measure X, IsProbabilityMeasure η ∧ η.Regular ∧
      ∀ f : C(X, ℝ), (∫ x, f x ∂η) = q.averageIntegral ν f := by
  obtain ⟨η, hprob, hreg, he⟩ :=
    (q.averageIntegral ν).exists_isProbabilityMeasure_integral_eq_div
      (by rw [q.averageIntegral_one]; exact zero_lt_one)
      (q.averageIntegral_nonneg ν)
  refine ⟨η, hprob, hreg, ?_⟩
  intro f
  simpa only [q.averageIntegral_one, div_one] using he f

/-- Finite-orbit factors inherit uniqueness for any indexed family of
commuting equivariant homeomorphisms.  For this problem the index is R². -/
theorem unique_probability_factor {H : Type*}
    (T : H → X ≃ₜ X) (U : H → Y ≃ₜ Y)
    (hT : ∀ (h : H) (g : G) (x : X), T h (g • x) = g • T h x)
    (hq : ∀ h x, q.map (T h x) = U h (q.map x))
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hunique : ∀ η : Measure X, IsProbabilityMeasure η →
      (∀ h, MeasurePreserving (T h) η η) → η = μ)
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (hν : ∀ h, MeasurePreserving (U h) ν ν) : ν = μ.map q.map := by
  obtain ⟨η, hprob, hreg, hint⟩ := q.exists_probability_lift ν
  letI : IsProbabilityMeasure η := hprob
  letI : η.Regular := hreg
  have hpull : η.map q.map = ν := by
    apply eq_of_regular_forall_integral_continuousMap_eq
    intro f
    rw [integral_map q.map.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    change (∫ x, (f.comp q.map) x ∂η) = ∫ y, f y ∂ν
    rw [hint]
    change (∫ y, q.average (f.comp q.map) y ∂ν) = ∫ y, f y ∂ν
    rw [q.average_pull]
  have hinv (h : H) : MeasurePreserving (T h) η η := by
    refine ⟨(T h).continuous.measurable, ?_⟩
    haveI : (η.map (T h)).Regular := Measure.Regular.map (T h)
    apply eq_of_regular_forall_integral_continuousMap_eq
    intro f
    rw [integral_map (T h).continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    change (∫ x, (f.comp ⟨T h, (T h).continuous⟩) x ∂η) = ∫ x, f x ∂η
    rw [hint, hint]
    change (∫ y, q.average (f.comp ⟨T h, (T h).continuous⟩) y ∂ν) =
      ∫ y, q.average f y ∂ν
    rw [q.average_equivariant (T h) (U h) (hT h) (hq h)]
    change (∫ y, q.average f (U h y) ∂ν) = ∫ y, q.average f y ∂ν
    rw [← integral_map (U h).continuous.measurable.aemeasurable
      (q.average f).continuous.aestronglyMeasurable, (hν h).map_eq]
  have hημ : η = μ := hunique η hprob hinv
  rw [← hημ]
  exact hpull.symm

#print axioms exists_probability_lift
#print axioms unique_probability_factor

end Measures
end Pisot79.CechBridge.OrbitQuotient

/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Unique invariant probability forces invariance under measurable symmetries
commuting with the real action.  This is the concrete deck-measure bridge.
-/
import ActualL2Dynamics
import Mathlib.Probability.ConditionalProbability

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace LiuLiuMath.Pisot79.SpectralBridge

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableConstVAdd ℝ X]
  (μ : Measure X) [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]

/-- A statement about probabilities and the actual real action only.  It is
independent of the spectrum and of all deck transformations. -/
def UniqueFlowProbability : Prop :=
  ∀ ν : Measure X, IsProbabilityMeasure ν →
    (∀ t : ℝ, MeasurePreserving (fun x : X => t +ᵥ x) ν ν) → ν = μ

theorem commuting_map_preserves_unique_probability
    (hunique : UniqueFlowProbability μ) (f : X → X) (hf : Measurable f)
    (hcomm : ∀ (t : ℝ) (x : X), f (t +ᵥ x) = t +ᵥ f x) :
    MeasurePreserving f μ μ := by
  have hi : ∀ t : ℝ, MeasurePreserving (fun x : X => t +ᵥ x) (μ.map f) (μ.map f) := by
    intro t
    refine ⟨measurable_const_vadd t, ?_⟩
    rw [Measure.map_map (measurable_const_vadd t) hf]
    have heq : (fun x : X => t +ᵥ x) ∘ f = f ∘ (fun x : X => t +ᵥ x) := by
      funext x
      exact (hcomm t x).symm
    rw [heq, ← Measure.map_map hf (measurable_const_vadd t),
      (measurePreserving_vadd t μ).map_eq]
  exact ⟨hf, hunique (μ.map f) inferInstance hi⟩

theorem unique_probability_deck_invariant
    {G : Type*} [Group G] [MulAction G X] [MeasurableConstSMul G X]
    (hunique : UniqueFlowProbability μ)
    (hcomm : ∀ (g : G) (t : ℝ) (x : X), g • (t +ᵥ x) = t +ᵥ (g • x)) :
    SMulInvariantMeasure G X μ where
  measure_preimage_smul g s hs :=
    (commuting_map_preserves_unique_probability μ hunique (fun x : X => g • x)
      (measurable_const_smul g) (hcomm g)).measure_preimage hs.nullMeasurableSet

/-- The unique invariant probability is ergodic for the whole real action.
The proof normalizes a restriction to an almost invariant measurable set; no
ergodicity or spectral conclusion is part of the uniqueness hypothesis. -/
theorem unique_probability_ergodic (hunique : UniqueFlowProbability μ) :
    ErgodicVAdd ℝ X μ where
  aeconst_of_forall_preimage_vadd_ae_eq {s} hs hinv := by
    by_cases hzero : μ s = 0
    · exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (by simpa [ae_iff] using hzero))
    · have hi : ∀ t : ℝ, MeasurePreserving (fun x : X => t +ᵥ x)
          (ProbabilityTheory.cond μ s) (ProbabilityTheory.cond μ s) := by
        intro t
        have hr : MeasurePreserving (fun x : X => t +ᵥ x)
            (μ.restrict s) (μ.restrict s) := by
          have hpre := (measurePreserving_vadd t μ).restrict_preimage hs
          rwa [Measure.restrict_congr_set (hinv t)] at hpre
        exact hr.smul_measure (μ s)⁻¹
      have heq : ProbabilityTheory.cond μ s = μ :=
        hunique _ (ProbabilityTheory.cond_isProbabilityMeasure hzero) hi
      have hcompl : μ sᶜ = 0 := by
        rw [← heq]
        simp [ProbabilityTheory.cond, hs]
      exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (by simpa [ae_iff, Set.compl_def] using hcompl))

end LiuLiuMath.Pisot79.SpectralBridge

#print axioms LiuLiuMath.Pisot79.SpectralBridge.unique_probability_deck_invariant
#print axioms LiuLiuMath.Pisot79.SpectralBridge.unique_probability_ergodic

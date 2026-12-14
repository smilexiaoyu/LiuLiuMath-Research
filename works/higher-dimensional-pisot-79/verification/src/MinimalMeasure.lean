/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

An invariant probability of a compact minimal real flow has full support.
This supplies positivity of the actual nonempty open tile cylinder.
-/
import ActualL2Dynamics
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Compact

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace LiuLiuMath.Pisot79.SpectralBridge

theorem invariant_probability_full_support
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction ℝ X]
    [ContinuousConstVAdd ℝ X] (μ : Measure X)
    [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]
    (hminimal : ∀ x : X, DenseRange (fun t : ℝ => t +ᵥ x)) :
    μ.IsOpenPosMeasure := by
  constructor
  intro U hU hUne hzero
  have hcover : (Set.univ : Set X) ⊆ ⋃ t : ℝ, (fun x : X => t +ᵥ x) ⁻¹' U := by
    intro x _
    obtain ⟨t, ht⟩ := (hminimal x).exists_mem_open hU hUne
    exact Set.mem_iUnion.mpr ⟨t, ht⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun t : ℝ => (fun x : X => t +ᵥ x) ⁻¹' U)
    (fun t => hU.preimage (continuous_const_vadd t)) hcover
  have hunion : μ (⋃ t ∈ s, (fun x : X => t +ᵥ x) ⁻¹' U) = 0 := by
    apply (measure_biUnion_null_iff s.countable_toSet).2
    intro t _
    rw [(measurePreserving_vadd t μ).measure_preimage hU.measurableSet.nullMeasurableSet]
    exact hzero
  have hle : μ Set.univ ≤ μ (⋃ t ∈ s, (fun x : X => t +ᵥ x) ⁻¹' U) := measure_mono hs
  rw [measure_univ, hunion] at hle
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ≥0∞) < 1)) hle

end LiuLiuMath.Pisot79.SpectralBridge

#print axioms LiuLiuMath.Pisot79.SpectralBridge.invariant_probability_full_support

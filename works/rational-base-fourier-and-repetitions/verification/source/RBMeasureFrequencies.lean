import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Dynamics.Ergodic.MeasurePreserving

open scoped BigOperators Topology
open MeasureTheory Filter Set

namespace RationalBase

noncomputable def visitsAverage {Y : Type*} (T : Y→Y) (B : Set Y) (N : Nat) (y : Y) : ℝ :=
  ((N+1:Nat):ℝ)⁻¹ * ∑ i ∈ Finset.range (N+1),(T^[i] ⁻¹' B).indicator (fun _ : Y => (1:ℝ)) y

theorem visitsAverage_bounds {Y : Type*} (T : Y→Y) (B : Set Y) (N : Nat) (y : Y) :
    0≤visitsAverage T B N y ∧ visitsAverage T B N y≤1 := by
  classical
  unfold visitsAverage
  have hn : (0:ℝ)<((N+1:Nat):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hlo (i : Nat) : 0≤(T^[i] ⁻¹' B).indicator (fun _ : Y => (1:ℝ)) y := by
    simp only [Set.indicator_apply]
    split_ifs <;> norm_num
  have hhi (i : Nat) : (T^[i] ⁻¹' B).indicator (fun _ : Y => (1:ℝ)) y≤1 := by
    simp only [Set.indicator_apply]
    split_ifs <;> norm_num
  refine ⟨mul_nonneg (le_of_lt (inv_pos.mpr hn)) (Finset.sum_nonneg (fun i _ => hlo i)),?_⟩
  calc
    _ ≤ ((N+1:Nat):ℝ)⁻¹*∑ _ ∈ Finset.range (N+1),(1:ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hhi i)) (le_of_lt (inv_pos.mpr hn))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,inv_mul_cancel₀ (ne_of_gt hn)]

theorem visitsAverage_integral {Y : Type*} [MeasurableSpace Y] (T : Y→Y) (B : Set Y)
    (hB : MeasurableSet B) (μ : Measure Y) [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (N : Nat) :
    ∫ y,visitsAverage T B N y ∂μ = μ.real B := by
  have hf (i : Nat) : Integrable ((T^[i] ⁻¹' B).indicator (fun _ : Y => (1:ℝ))) μ :=
    (integrable_const 1).indicator (hT.measurable.iterate i hB)
  simp only [visitsAverage,integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  have he (i : Nat) :
      ∫ y,(T^[i] ⁻¹' B).indicator (fun _ : Y => (1:ℝ)) y ∂μ=μ.real B := by
    change ∫ y,(T^[i] ⁻¹' B).indicator 1 y ∂μ=μ.real B
    rw [integral_indicator_one (hT.measurable.iterate i hB),Measure.real,
      (hT.iterate i).measure_preimage hB.nullMeasurableSet]
    rfl
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀,
    one_mul]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)

theorem invariant_measure_matches_visits_limit {Y : Type*} [MeasurableSpace Y]
    (T : Y→Y) (B : Set Y) (hB : MeasurableSet B) (μ : Measure Y) [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (a : ℝ)
    (hL : ∀ y : Y, Tendsto (fun N => visitsAverage T B N y) atTop (𝓝 a)) :
    μ.real B=a := by
  have hm (N : Nat) : AEStronglyMeasurable (visitsAverage T B N) μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.const_mul _ _
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.indicator (hT.measurable.iterate i hB)
  have hb (N : Nat) (y : Y) : ‖visitsAverage T B N y‖≤(1:ℝ) := by
    obtain ⟨h0,h1⟩ := visitsAverage_bounds T B N y
    simpa only [Real.norm_eq_abs,abs_of_nonneg h0] using h1
  have hd := tendsto_integral_of_dominated_convergence (μ:=μ) (f:=fun _ : Y => a)
    (fun _ : Y => (1:ℝ)) hm (integrable_const 1)
      (fun N => Filter.Eventually.of_forall (hb N)) (Filter.Eventually.of_forall hL)
  simp only [visitsAverage_integral T B hB μ hT,integral_const,probReal_univ,
    one_smul] at hd
  exact tendsto_nhds_unique tendsto_const_nhds hd

/-- Any one-step invariant probability is determined by the actual
pointwise frequency limits on a generating cylinder π-system. -/
theorem invariant_probability_unique_of_visit_frequencies {Y : Type*} [MeasurableSpace Y]
    (T : Y→Y) (C : Set (Set Y)) (hC : IsPiSystem C)
    (hgen : ‹MeasurableSpace Y› = MeasurableSpace.generateFrom C) (v : Set Y→ℝ)
    (h : ∀ B∈C,∀ y : Y,Tendsto (fun N => visitsAverage T B N y) atTop (𝓝 (v B)))
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MeasurePreserving T μ μ) (hν : MeasurePreserving T ν ν) :
    μ=ν := by
  apply ext_of_generate_finite C hgen hC _ (by simp)
  intro B hB
  have hs : MeasurableSet B := by rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom hB
  have h1 := invariant_measure_matches_visits_limit T B hs μ hμ (v B) (h B hB)
  have h2 := invariant_measure_matches_visits_limit T B hs ν hν (v B) (h B hB)
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ B),
    ENNReal.ofReal_toReal (measure_ne_top ν B)] using
      congrArg ENNReal.ofReal (h1.trans h2.symm)

#print axioms invariant_probability_unique_of_visit_frequencies
end RationalBase

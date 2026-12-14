/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.TailError

/-!
# Limits forced by the first mismatch gap

The starting point of the first possible discrepancy tends to infinity. The
entire prefix error therefore tends to zero. These conclusions use the actual
first-gap field of the witness and its diverging shifts.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

open Filter
open scoped Topology

variable {a : ℕ → ℤ} {β : ℂ} {η : ℝ}

/-- The first left endpoint tends to infinity in the natural-number order. -/
theorem SparseMismatchWitness.first_lo_tendsto_atTop
    (w : SparseMismatchWitness a β η) :
    Tendsto (fun n => w.lo n 0) atTop atTop := by
  obtain ⟨c, hc, hgap⟩ := w.lower_gaps
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((b : ℝ) / c)
  exact ((w.shift_tendsto.eventually_ge_atTop N).and hgap).mono fun n hn => by
    have hbN : (b : ℝ) < c * (N : ℝ) := by
      simpa [mul_comm] using (div_lt_iff₀ hc).mp hN
    have hb : (b : ℝ) ≤ c * (w.shift n : ℝ) :=
      hbN.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.1) hc.le)
    exact_mod_cast hb.trans hn.2.1

/-- The untruncated prefix error tends to zero, independently of algebraicity.
This is the limit that removes the remaining constant core coefficient after
the first Subspace Theorem relation has been split into blocks. -/
theorem SparseMismatchWitness.core_error_tendsto_zero
    (w : SparseMismatchWitness a β η) {B : ℕ} {α : ℂ}
    (hB : ∀ i, |a i| ≤ (B : ℤ)) (hβ : 1 < ‖β‖)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) α) :
    Tendsto (fun n => α * (β ^ w.shift n - 1) - prefixCoordinate a β (w.shift n))
      atTop (𝓝 0) := by
  have hq : 0 ≤ ‖β‖⁻¹ := inv_nonneg.mpr (norm_nonneg β)
  have hq1 : ‖β‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hp : Tendsto (fun n => (‖β‖⁻¹) ^ w.lo n 0) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).comp w.first_lo_tendsto_atTop
  have hbound : Tendsto
      (fun n => (2 * (B : ℝ) * ‖β‖⁻¹ * (1 - ‖β‖⁻¹)⁻¹) * (‖β‖⁻¹) ^ w.lo n 0)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul (2 * (B : ℝ) * ‖β‖⁻¹ * (1 - ‖β‖⁻¹)⁻¹)
  exact squeeze_zero_norm (w.norm_prefix_error_le hB hβ hα) hbound

end

end Papers.periodic_ar_algebraic_transcendence

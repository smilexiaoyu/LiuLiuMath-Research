/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.FixedBaseTarget
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact shift identities and geometric tails

The index of the first tail term is recorded explicitly. The complex base is
arbitrary of norm greater than one; the integer sequence may contain negative
values. No algebraicity assumption is used in these analytic lemmas.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

open Filter
open scoped BigOperators

/-- Absolute convergence of a bounded complex sequence in a complex base. -/
theorem norm_summable_div_pow_of_bounded {f : ℕ → ℂ} {B : ℝ} {β : ℂ}
    (hB : ∀ i, ‖f i‖ ≤ B) (hβ : 1 < ‖β‖) :
    Summable (fun i : ℕ => ‖f i / β ^ (i + 1)‖) := by
  have hq : 0 ≤ ‖β‖⁻¹ := inv_nonneg.mpr (norm_nonneg β)
  have hq1 : ‖β‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hg := (summable_geometric_of_lt_one hq hq1).mul_left (B * ‖β‖⁻¹)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hg
  calc
    ‖f i / β ^ (i + 1)‖ = ‖f i‖ * (‖β‖⁻¹) ^ (i + 1) := by
      simp [norm_pow, div_eq_mul_inv]
    _ ≤ B * (‖β‖⁻¹) ^ (i + 1) :=
      mul_le_mul_of_nonneg_right (hB i) (pow_nonneg hq _)
    _ = (B * ‖β‖⁻¹) * (‖β‖⁻¹) ^ i := by ring

/-- Convergence is established independently of every sparse-mismatch hypothesis. -/
theorem summable_div_pow_of_bounded {f : ℕ → ℂ} {B : ℝ} {β : ℂ}
    (hB : ∀ i, ‖f i‖ ≤ B) (hβ : 1 < ‖β‖) :
    Summable (fun i : ℕ => f i / β ^ (i + 1)) :=
  (norm_summable_div_pow_of_bounded hB hβ).of_norm

/-- A tail starting at the exact integer index `N`. -/
theorem norm_tail_div_pow_le {f : ℕ → ℂ} {B : ℝ} {β : ℂ}
    (hB : ∀ i, ‖f i‖ ≤ B) (hβ : 1 < ‖β‖) (N : ℕ) :
    ‖∑' i : ℕ, f (i + N) / β ^ (i + N + 1)‖ ≤
      B * (‖β‖⁻¹) ^ (N + 1) * (1 - ‖β‖⁻¹)⁻¹ := by
  have hq : 0 ≤ ‖β‖⁻¹ := inv_nonneg.mpr (norm_nonneg β)
  have hq1 : ‖β‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hg := (summable_geometric_of_lt_one hq hq1).mul_left
    (B * (‖β‖⁻¹) ^ (N + 1))
  have hs := (summable_nat_add_iff N).mpr (norm_summable_div_pow_of_bounded hB hβ)
  have hle (i : ℕ) : ‖f (i + N) / β ^ (i + N + 1)‖ ≤
      (B * (‖β‖⁻¹) ^ (N + 1)) * (‖β‖⁻¹) ^ i := by
    calc
      ‖f (i + N) / β ^ (i + N + 1)‖ =
          ‖f (i + N)‖ * (‖β‖⁻¹) ^ (i + N + 1) := by
        simp [norm_pow, div_eq_mul_inv]
      _ ≤ B * (‖β‖⁻¹) ^ (i + N + 1) :=
        mul_le_mul_of_nonneg_right (hB _) (pow_nonneg hq _)
      _ = (B * (‖β‖⁻¹) ^ (N + 1)) * (‖β‖⁻¹) ^ i := by
        rw [show i + N + 1 = (N + 1) + i by omega, pow_add]
        ring
  calc
    ‖∑' i : ℕ, f (i + N) / β ^ (i + N + 1)‖ ≤
        ∑' i : ℕ, ‖f (i + N) / β ^ (i + N + 1)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' i : ℕ, (B * (‖β‖⁻¹) ^ (N + 1)) * (‖β‖⁻¹) ^ i :=
      Summable.tsum_le_tsum hle hs hg
    _ = B * (‖β‖⁻¹) ^ (N + 1) * (1 - ‖β‖⁻¹)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1]

/-- The prefix coordinate with the exact normalized exponents `s-i-1`.
Within the sum, `i+1 ≤ s`, so natural subtraction never truncates a negative exponent. -/
@[expose] noncomputable def prefixCoordinate (a : ℕ → ℤ) (β : ℂ) (s : ℕ) : ℂ :=
  ∑ i ∈ Finset.range s, (a i : ℂ) * β ^ (s - (i + 1))

/-- Multiplication of a normalized prefix by `β^s` gives the genuine prefix polynomial. -/
theorem prefixCoordinate_eq_mul_sum (a : ℕ → ℤ) {β : ℂ} (hβ : β ≠ 0) (s : ℕ) :
    prefixCoordinate a β s = (∑ i ∈ Finset.range s, (a i : ℂ) / β ^ (i + 1)) * β ^ s := by
  rw [prefixCoordinate, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i + 1 ≤ s := Finset.mem_range.mp hi
  rw [pow_sub₀ β hβ hle]
  ring

/-- Integer boundedness supplies the complex norm bound used in the estimates. -/
theorem intCast_norm_le_of_abs_le {a : ℕ → ℤ} {B : ℕ}
    (hB : ∀ i, |a i| ≤ (B : ℤ)) (i : ℕ) : ‖(a i : ℂ)‖ ≤ (B : ℝ) := by
  simpa using (show (|a i| : ℝ) ≤ (B : ℝ) from by exact_mod_cast hB i)

/-- The normalized integer series has an actual sum. -/
theorem integer_series_hasSum {a : ℕ → ℤ} {B : ℕ} {β : ℂ}
    (hB : ∀ i, |a i| ≤ (B : ℤ)) (hβ : 1 < ‖β‖) :
    HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1))
      (∑' i : ℕ, (a i : ℂ) / β ^ (i + 1)) :=
  (summable_div_pow_of_bounded (intCast_norm_le_of_abs_le hB) hβ).hasSum

/-- The exact shifted-series identity, with no suppressed initial term. -/
theorem shifted_series_identity {a : ℕ → ℤ} {B : ℕ} {β α : ℂ}
    (hB : ∀ i, |a i| ≤ (B : ℤ)) (hβ : 1 < ‖β‖)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) α) (s : ℕ) :
    α * (β ^ s - 1) - prefixCoordinate a β s =
      ∑' i : ℕ, ((a (s + i) - a i : ℤ) : ℂ) / β ^ (i + 1) := by
  have hb0 : β ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hβ)
  have hs := hα.summable
  have hshift : Summable (fun i : ℕ => (a (s + i) : ℂ) / β ^ (i + 1)) :=
    summable_div_pow_of_bounded (fun i => intCast_norm_le_of_abs_le hB (s + i)) hβ
  have heq := congrArg (fun z : ℂ => z * β ^ s) (hs.sum_add_tsum_nat_add s)
  rw [hα.tsum_eq, add_mul, ← prefixCoordinate_eq_mul_sum a hb0 s,
    ← tsum_mul_right] at heq
  have hcancel (i : ℕ) :
      ((a (i + s) : ℂ) / β ^ (i + s + 1)) * β ^ s =
        (a (s + i) : ℂ) / β ^ (i + 1) := by
    rw [show i + s + 1 = (i + 1) + s by omega, pow_add, Nat.add_comm i s]
    field_simp
  simp_rw [hcancel] at heq
  have hdiff : (∑' i : ℕ, ((a (s + i) - a i : ℤ) : ℂ) / β ^ (i + 1)) =
      (∑' i : ℕ, (a (s + i) : ℂ) / β ^ (i + 1)) - α := by
    simp_rw [Int.cast_sub, sub_div]
    rw [hshift.tsum_sub hs, hα.tsum_eq]
  rw [hdiff]
  linear_combination -heq

/-- Dividing the prefix coordinate by the shift power recovers the true partial sum. -/
theorem prefixCoordinate_div_pow (a : ℕ → ℤ) {β : ℂ} (hβ : β ≠ 0) (s : ℕ) :
    prefixCoordinate a β s / β ^ s =
      ∑ i ∈ Finset.range s, (a i : ℂ) / β ^ (i + 1) := by
  rw [prefixCoordinate_eq_mul_sum a hβ s, mul_div_cancel_right₀ _ (pow_ne_zero _ hβ)]

/-- The scaled prefix coordinate tends to the represented number along any diverging shifts. -/
theorem prefixCoordinate_div_pow_tendsto {a : ℕ → ℤ} {β α : ℂ} (hβ : β ≠ 0)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) α)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => prefixCoordinate a β (s n) / β ^ s n) atTop (nhds α) := by
  simpa only [prefixCoordinate_div_pow a hβ, Function.comp_def] using hα.tendsto_sum_nat.comp hs

end

end Papers.periodic_ar_algebraic_transcendence

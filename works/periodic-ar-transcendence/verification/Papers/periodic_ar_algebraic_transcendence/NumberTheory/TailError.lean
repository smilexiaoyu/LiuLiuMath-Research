/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.TailIdentity
public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.IntervalCover
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The actual mismatch sum and its remainder

These bounds use the cover by the actual discrepancy intervals. The remainder
after the interval ending at `T` starts at the integer position `T+1`, hence
its first power in the normalized series is `β^(-(T+2))`.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

open Filter
open scoped BigOperators

variable {a : ℕ → ℤ} {B : ℕ} {β α : ℂ} {η : ℝ}

/-- Signed digit differences are bounded uniformly, independently of the shift. -/
theorem intDifference_norm_le (hB : ∀ i, |a i| ≤ (B : ℤ)) (s i : ℕ) :
    ‖((a (s + i) - a i : ℤ) : ℂ)‖ ≤ 2 * (B : ℝ) := by
  rw [Int.cast_sub]
  calc
    ‖(a (s + i) : ℂ) - (a i : ℂ)‖ ≤ ‖(a (s + i) : ℂ)‖ + ‖(a i : ℂ)‖ :=
      norm_sub_le _ _
    _ ≤ (B : ℝ) + B :=
      add_le_add (intCast_norm_le_of_abs_le hB _) (intCast_norm_le_of_abs_le hB _)
    _ = 2 * (B : ℝ) := by ring

/-- Absolute convergence for the signed discrepancy series. -/
theorem mismatch_series_summable (hB : ∀ i, |a i| ≤ (B : ℤ))
    (hβ : 1 < ‖β‖) (s : ℕ) :
    Summable (fun i : ℕ => ((a (s + i) - a i : ℤ) : ℂ) / β ^ (i + 1)) :=
  summable_div_pow_of_bounded (intDifference_norm_le hB s) hβ

/-- The interval remainder is exactly the tail after its closed right endpoint. -/
theorem SparseMismatchWitness.remainder_eq_tail (w : SparseMismatchWitness a β η)
    (hB : ∀ i, |a i| ≤ (B : ℤ)) (hβ : 1 < ‖β‖)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) α) (n m : ℕ) :
    α * (β ^ w.shift n - 1) - prefixCoordinate a β (w.shift n) -
        (∑ j ∈ Finset.range (m + 1),
          mismatchBlock a β (w.shift n) (w.lo n j) (w.hi n j)) =
      ∑' i : ℕ,
        ((a (w.shift n + (i + (w.hi n m + 1))) - a (i + (w.hi n m + 1)) : ℤ) : ℂ) /
          β ^ (i + (w.hi n m + 1) + 1) := by
  rw [shifted_series_identity hB hβ hα, w.sum_mismatchBlock_eq_prefix]
  have hs := (mismatch_series_summable hB hβ (w.shift n)).sum_add_tsum_nat_add
    (w.hi n m + 1)
  linear_combination -hs

/-- The exponentially small remainder, in the exact scale required by both
applications of the Subspace Theorem. -/
theorem SparseMismatchWitness.norm_remainder_le (w : SparseMismatchWitness a β η)
    (hB : ∀ i, |a i| ≤ (B : ℤ)) (hβ : 1 < ‖β‖)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) α) (n m : ℕ) :
    ‖α * (β ^ w.shift n - 1) - prefixCoordinate a β (w.shift n) -
        (∑ j ∈ Finset.range (m + 1),
          mismatchBlock a β (w.shift n) (w.lo n j) (w.hi n j))‖ ≤
      (2 * (B : ℝ) * (‖β‖⁻¹) ^ 2 * (1 - ‖β‖⁻¹)⁻¹) * (‖β‖⁻¹) ^ w.hi n m := by
  rw [w.remainder_eq_tail hB hβ hα]
  have ht := norm_tail_div_pow_le (intDifference_norm_le hB (w.shift n)) hβ
    (w.hi n m + 1)
  convert ht using 1
  rw [show w.hi n m + 1 + 1 = 2 + w.hi n m by omega, pow_add]
  ring

/-- The entire prefix error starts only at the first genuine mismatch interval. -/
theorem SparseMismatchWitness.prefix_error_eq_tail (w : SparseMismatchWitness a β η)
    (hB : ∀ i, |a i| ≤ (B : ℤ)) (hβ : 1 < ‖β‖)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) α) (n : ℕ) :
    α * (β ^ w.shift n - 1) - prefixCoordinate a β (w.shift n) =
      ∑' i : ℕ,
        ((a (w.shift n + (i + w.lo n 0)) - a (i + w.lo n 0) : ℤ) : ℂ) /
          β ^ (i + w.lo n 0 + 1) := by
  rw [shifted_series_identity hB hβ hα]
  have hs := (mismatch_series_summable hB hβ (w.shift n)).sum_add_tsum_nat_add
    (w.lo n 0)
  have hz : (∑ i ∈ Finset.range (w.lo n 0),
      ((a (w.shift n + i) - a i : ℤ) : ℂ) / β ^ (i + 1)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [w.discrepancy_eq_zero_before_first n (Finset.mem_range.mp hi)]
    simp
  rw [hz, zero_add] at hs
  exact hs.symm

/-- A bound that tends to zero with the first mismatch position. -/
theorem SparseMismatchWitness.norm_prefix_error_le (w : SparseMismatchWitness a β η)
    (hB : ∀ i, |a i| ≤ (B : ℤ)) (hβ : 1 < ‖β‖)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) α) (n : ℕ) :
    ‖α * (β ^ w.shift n - 1) - prefixCoordinate a β (w.shift n)‖ ≤
      (2 * (B : ℝ) * ‖β‖⁻¹ * (1 - ‖β‖⁻¹)⁻¹) * (‖β‖⁻¹) ^ w.lo n 0 := by
  rw [w.prefix_error_eq_tail hB hβ hα]
  have ht := norm_tail_div_pow_le (intDifference_norm_le hB (w.shift n)) hβ
    (w.lo n 0)
  convert ht using 1
  rw [pow_succ]
  ring

end

end Papers.periodic_ar_algebraic_transcendence

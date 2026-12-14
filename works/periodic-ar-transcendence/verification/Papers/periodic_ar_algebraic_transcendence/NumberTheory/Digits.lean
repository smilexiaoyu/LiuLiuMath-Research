/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.Places
public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.FixedBaseTarget

/-!
# Prefix and discrepancy coordinates in a number field

Indexing follows the normalized series in the target, starting with the coefficient of
the inverse base. The estimates apply to signed digits and to closed intervals.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence.FixedBase

public section

open NumberField Height Finset

variable {K : Type*} [Field K] {a : ℕ → ℤ} {b : K} {s l h : ℕ} {D : ℝ}

/-- The polynomial obtained by multiplying the first `s` terms by `b ^ s`. -/
@[expose] def initial (a : ℕ → ℤ) (b : K) (s : ℕ) : K :=
  ∑ i ∈ range s, (a i : K) * b ^ (s - (i + 1))

/-- One discrepancy interval with its original exponents. -/
@[expose] def block (a : ℕ → ℤ) (b : K) (s l h : ℕ) : K :=
  ∑ i ∈ Icc l h, ((a (s + i) - a i : ℤ) : K) / b ^ (i + 1)

/-- A uniform bound for the original and differenced digits. -/
structure Digits (a : ℕ → ℤ) (D : ℝ) : Prop where
  one_le : 1 ≤ D
  digit : ∀ i, |(a i : ℝ)| ≤ D
  diff : ∀ s i, |((a (s + i) - a i : ℤ) : ℝ)| ≤ D

theorem exists_digits (ha : ∃ B : ℕ, ∀ i, |a i| ≤ (B : ℤ)) : ∃ D, Digits a D := by
  obtain ⟨B, hB⟩ := ha
  have h (i : ℕ) : |(a i : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hB i
  refine ⟨2 * B + 1, ?_, ?_, ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) B]
  · intro i
    exact (h _).trans (by linarith [Nat.cast_nonneg (α := ℝ) B])
  · intro s i
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans (by linarith))

theorem map_initial (φ : K →+* ℂ) (a : ℕ → ℤ) (b : K) (s : ℕ) :
    φ (initial a b s) = ∑ i ∈ range s, (a i : ℂ) * φ b ^ (s - (i + 1)) := by
  simp [initial]

theorem map_block (φ : K →+* ℂ) (a : ℕ → ℤ) (b : K) (s l h : ℕ) :
    φ (block a b s l h) = mismatchBlock a (φ b) s l h := by
  simp [block, mismatchBlock]

theorem int_bound (v : AbsoluteValue K ℝ) (z : ℤ) : v (z : K) ≤ |(z : ℝ)| := by
  have h (n : ℕ) : v (n : K) ≤ (n : ℝ) := by
    simpa using v.sum_le (range n) (fun _ => (1 : K))
  rcases z with n | n
  · simpa using h n
  · rw [Int.negSucc_eq, Int.cast_neg, v.map_neg, Int.cast_neg, abs_neg]
    exact (by simpa using h (n + 1) : v (↑(↑n + 1 : ℤ) : K) ≤ ((↑n + 1 : ℤ) : ℝ)).trans
      (le_abs_self _)

theorem sum_bound {ι : Type*} {I : Finset ι} {f : ι → K} (v : AbsoluteValue K ℝ)
    {C : ℝ} (h : ∀ i ∈ I, v (f i) ≤ C) : v (∑ i ∈ I, f i) ≤ I.card * C := by
  refine (v.sum_le _ _).trans ?_
  simpa using sum_le_sum (s := I) h

theorem card_interval (hlh : l ≤ h) : (Icc l h).card = h - l + 1 := by
  rw [Nat.card_Icc]
  omega

theorem initial_le (ha : Digits a D) (v : AbsoluteValue K ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hv : v b ≤ B) (s : ℕ) : v (initial a b s) ≤ s * (D * B ^ s) := by
  conv_rhs => lhs; rw [← card_range s]
  refine sum_bound v fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_mul ((int_bound v _).trans (ha.digit i))
    ((pow_le_pow_left₀ (v.nonneg _) hv _).trans (pow_le_pow_right₀ hB (Nat.sub_le _ _)))
    (pow_nonneg (v.nonneg _) _) (zero_le_one.trans ha.one_le)

theorem scale_block (a : ℕ → ℤ) (hb : b ≠ 0) (s l h : ℕ) :
    b ^ (h + 1) * block a b s l h =
      ∑ i ∈ Icc l h, ((a (s + i) - a i : ℤ) : K) * b ^ (h - i) := by
  rw [block, Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih := (mem_Icc.mp hi).2
  rw [show h - i = h + 1 - (i + 1) by omega, pow_sub₀ b hb (by omega)]
  simp only [div_eq_mul_inv]
  ring

theorem scale_block_le (ha : Digits a D) (hb : b ≠ 0) (v : AbsoluteValue K ℝ)
    {B : ℝ} (hB : 1 ≤ B) (hv : v b ≤ B) (s : ℕ) (hlh : l ≤ h) :
    v (b ^ (h + 1) * block a b s l h) ≤
      ((h - l + 1 : ℕ) : ℝ) * (D * B ^ (h - l + 1)) := by
  rw [scale_block a hb, ← card_interval hlh]
  refine sum_bound v fun i hi => ?_
  have hli := (mem_Icc.mp hi).1
  rw [map_mul, map_pow, card_interval hlh]
  exact mul_le_mul ((int_bound v _).trans (ha.diff s i))
    ((pow_le_pow_left₀ (v.nonneg _) hv _).trans (pow_le_pow_right₀ hB (by omega)))
    (pow_nonneg (v.nonneg _) _) (zero_le_one.trans ha.one_le)

theorem block_le (ha : Digits a D) (v : AbsoluteValue K ℝ) {B : ℝ} (hB : 1 ≤ B)
    (hv : v b⁻¹ ≤ B) (s : ℕ) (hlh : l ≤ h) :
    v (block a b s l h) ≤ ((h - l + 1 : ℕ) : ℝ) * (D * B ^ (h + 1)) := by
  rw [← card_interval hlh]
  refine sum_bound v fun i hi => ?_
  have hih := (mem_Icc.mp hi).2
  rw [div_eq_mul_inv, ← inv_pow, map_mul, map_pow]
  exact mul_le_mul ((int_bound v _).trans (ha.diff s i))
    ((pow_le_pow_left₀ (v.nonneg _) hv _).trans (pow_le_pow_right₀ hB (by omega)))
    (pow_nonneg (v.nonneg _) _) (zero_le_one.trans ha.one_le)

/-- A cut to the right of a block clears its denominators. -/
theorem earlier_le (ha : Digits a D) (hb : b ≠ 0) (v : AbsoluteValue K ℝ) (hv : v b ≤ 1)
    (s : ℕ) {r : ℕ} (hr : h + 1 ≤ r) :
    v (b ^ r * block a b s l h) ≤ (Icc l h).card * D := by
  rw [block, Finset.mul_sum]
  refine sum_bound v fun i hi => ?_
  have hih := (mem_Icc.mp hi).2
  rw [mul_div_assoc', mul_comm (b ^ r), mul_div_assoc, div_eq_mul_inv, ← pow_sub₀ b hb (by omega),
    map_mul, map_pow]
  exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) hv)).trans
    ((int_bound v _).trans (ha.diff s i))

/-- A cut to the left of a block leaves only inverse powers. -/
theorem later_le (ha : Digits a D) (hb : b ≠ 0) (v : AbsoluteValue K ℝ) (hv : 1 ≤ v b)
    (s : ℕ) {r : ℕ} (hr : r ≤ l + 1) :
    v (b ^ r * block a b s l h) ≤ (Icc l h).card * D := by
  rw [block, Finset.mul_sum]
  refine sum_bound v fun i hi => ?_
  have hli := (mem_Icc.mp hi).1
  rw [mul_div_assoc', mul_comm (b ^ r), mul_div_assoc, ← inv_div, div_eq_mul_inv,
    ← pow_sub₀ b hb (by omega), map_mul, map_inv₀, map_pow]
  exact (mul_le_of_le_one_right (v.nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hv))).trans
    ((int_bound v _).trans (ha.diff s i))

variable [NumberField K] {S : Finset (FinitePlace K)}

theorem integral_initial (hS : ∀ v : FinitePlace K, v ∉ S → v b = 1)
    (a : ℕ → ℤ) (s : ℕ) : integralAt S (initial a b s) := by
  intro v hv
  refine finite_sum_le_one v fun i _ => ?_
  rw [map_mul, map_pow, hS v hv, one_pow, mul_one]
  exact int_le_one v _

theorem integral_block (hS : ∀ v : FinitePlace K, v ∉ S → v b = 1)
    (a : ℕ → ℤ) (s l h : ℕ) : integralAt S (block a b s l h) := by
  intro v hv
  refine finite_sum_le_one v fun i _ => ?_
  rw [map_div₀, map_pow, hS v hv, one_pow, div_one]
  exact int_le_one v _

end

end Papers.periodic_ar_algebraic_transcendence.FixedBase

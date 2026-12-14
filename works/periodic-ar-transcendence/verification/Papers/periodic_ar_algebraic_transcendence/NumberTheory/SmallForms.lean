/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.ProductBounds
public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.TailIdentity
import Papers.periodic_ar_algebraic_transcendence.NumberTheory.TailError

/-!
# Checking the approximation inequalities for the two actual vectors

The exponential estimates use a quarter of the logarithm of the base norm for
each of the tail constant, the omitted coordinate, the retained blocks, and the
final saving. Each estimate is valid on the selected support, including if the
distinguished form is exactly zero.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence.FixedBase

public section

open NumberField Height Finset

open Filter Module Real

variable {K F : Type*} [Field K] [Field F] {a : ℕ → ℤ}
  {b : K} {β α : ℂ} {η D r : ℝ} {B : ℕ}

theorem decay_tail (hβ : 1 < ‖β‖) (hr : 0 < r) (hrβ : 4 * r = log ‖β‖) (M : ℝ) :
    ∀ᶠ t : ℕ in atTop, M * (‖β‖⁻¹) ^ t ≤ exp (-(3 * (r * t))) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_exp_iff.mpr hr)).eventually
    (eventually_ge_atTop M)
  filter_upwards [h] with t ht
  refine (mul_le_mul_of_nonneg_right ht (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)).trans_eq ?_
  rw [← exp_nat_mul, inv_pow, ← exp_log (pow_pos (zero_lt_one.trans hβ) t),
    log_pow, ← hrβ, ← exp_neg, ← exp_add]
  congr 1
  ring

namespace Selection

variable (p : Selection) (W : SparseMismatchWitness a β η)

/-- Once the shift is bounded by the chosen endpoint, the latter tends to infinity. -/
theorem endpoint_tendsto {A : ℝ} (he : ∀ᶠ n in atTop, p.bounds W A r n) :
    Tendsto (fun n => W.hi n p.m) atTop atTop :=
  tendsto_atTop_mono' atTop (he.mono fun _ hn => hn.1) W.shift_tendsto

theorem small_tail (hB : ∀ i, |a i| ≤ (B : ℤ)) (hβ : 1 < ‖β‖)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) α)
    (hr : 0 < r) (hrβ : 4 * r = log ‖β‖) {A : ℝ}
    (he : ∀ᶠ n in atTop, p.bounds W A r n) :
    ∀ᶠ n in atTop, ‖α * (β ^ W.shift n - 1) - prefixCoordinate a β (W.shift n) -
        (∑ j ∈ range (p.m + 1), mismatchBlock a β (W.shift n) (W.lo n j) (W.hi n j))‖ ≤
      exp (-(3 * (r * W.hi n p.m))) := by
  filter_upwards [(p.endpoint_tendsto W he).eventually
    (decay_tail hβ hr hrβ (2 * (B : ℝ) * (‖β‖⁻¹) ^ 2 * (1 - ‖β‖⁻¹)⁻¹))]
    with n hn using (W.norm_remainder_le hB hβ hα n p.m).trans hn

theorem map_retained (φ : K →+* ℂ) (hφ : φ b = β) {n : ℕ} (hn : p.active W b n) :
    ∑ i : p.J, φ (p.blocks W b n i) =
      ∑ j ∈ range (p.m + 1), mismatchBlock a β (W.shift n) (W.lo n j) (W.hi n j) := by
  simp only [blocks]
  rw [← map_sum, p.retained_sum W hn, map_sum]
  exact sum_congr rfl fun j _ => by rw [term, map_block, hφ]

variable [NumberField K] [Algebra K F] (q : Control b D)
  (φ : K →+* ℂ) (ψ : F →+* ℂ) (u : F)

/-- The algebraic-coefficient approximation bound for the prefix vector. -/
theorem first_estimate (ha : Digits a D) (hB : ∀ i, |a i| ≤ (B : ℤ))
    (hβ : 1 < ‖β‖) (hφ : φ b = β) (hψ : ∀ x, ψ (algebraMap K F x) = φ x)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) (ψ u))
    (hr : 0 < r) (hrβ : 4 * r = log ‖β‖)
    (he : ∀ᶠ n in atTop, p.bounds W q.rate r n) :
    ∀ᶠ n in atTop, p.active W b n →
      ‖ψ (firstForm u (fun i => algebraMap K F (p.point W b n i)))‖ ^
          (InfinitePlace.mk φ).mult * cofactor q.S (InfinitePlace.mk φ) (pivot p.J)
            (p.point W b n) ≤
        mulHeight (p.point W b n) ^ (-(r / (2 * q.rate))) := by
  have hb : b ≠ 0 := by
    intro h
    rw [← hφ, h, map_zero, norm_zero] at hβ
    exact (not_lt.mpr zero_le_one) hβ
  filter_upwards [he, (p.endpoint_tendsto W he).eventually (eventually_ge_atTop 1),
    p.small_tail W hB hβ hα hr hrβ he] with n hd ht htail hn
  refine product_bound _ _ _ (norm_nonneg _) hr (Nat.cast_nonneg _) q.rate_pos
    (p.point_height W q ha ht hd.1) ?_ (p.point_cofactor W q ha hb _ hd)
  rw [point, first_value ψ φ hψ, map_pow, map_initial, p.map_retained W φ hφ hn, hφ]
  exact htail

/-- The second bound is proved only on the frequent set where the first core
has already vanished. In particular the marked coordinate is still nonzero. -/
theorem second_estimate (ha : Digits a D) (hB : ∀ i, |a i| ≤ (B : ℤ))
    (hβ : 1 < ‖β‖) (hφ : φ b = β) (hψ : ∀ x, ψ (algebraMap K F x) = φ x)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) (ψ u))
    (hr : 0 < r) (hrβ : 4 * r = log ‖β‖)
    (he : ∀ᶠ n in atTop, p.bounds W q.rate r n) :
    ∀ᶠ n in atTop, p.active W b n ∧
        ψ u * (φ b ^ W.shift n - 1) - φ (initial a b (W.shift n)) = 0 →
      ‖ψ (totalForm (fun i => algebraMap K F (p.blocks W b n i)))‖ ^
          (InfinitePlace.mk φ).mult * cofactor q.S (InfinitePlace.mk φ) p.k (p.blocks W b n) ≤
        mulHeight (p.blocks W b n) ^ (-(r / (2 * q.rate))) := by
  have hb : b ≠ 0 := by
    intro h
    rw [← hφ, h, map_zero, norm_zero] at hβ
    exact (not_lt.mpr zero_le_one) hβ
  filter_upwards [he, (p.endpoint_tendsto W he).eventually (eventually_ge_atTop 1),
    p.small_tail W hB hβ hα hr hrβ he] with n hd ht htail hn
  obtain ⟨hn, hzero⟩ := hn
  refine product_bound _ _ _ (norm_nonneg _) hr (Nat.cast_nonneg _) q.rate_pos
    (p.blocks_height W q ha ht hn) ?_ (p.blocks_cofactor W q ha hb _ hd hn)
  rw [map_initial, hφ] at hzero
  rw [prefixCoordinate, hzero, zero_sub, norm_neg] at htail
  rw [total_value ψ φ hψ, p.map_retained W φ hφ hn]
  exact htail

end Selection

end

end Papers.periodic_ar_algebraic_transcendence.FixedBase

/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Limit
public import Papers.periodic_ar_algebraic_transcendence.Seed
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# The base, absolute convergence, and the target of Theorem 1.1

`MainStatement` records the exact target. Its proof is `periodic_ar_transcendence`
in the separate Main module.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence

public section

variable {A : Type*} {β : ℂ}

theorem inverse_base (hβ : 1 < ‖β‖) : ‖β⁻¹‖ < 1 ∧ β⁻¹ ≠ 0 := by
  refine ⟨?_, inv_ne_zero (norm_pos_iff.mp (lt_trans zero_lt_one hβ))⟩
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ hβ

theorem seed_at_base [DecidableEq A] {d : A → ℤ} (hd : Nonconstant d) (hβ : 1 < ‖β‖)
    (p : List A) (a : A) (h : ℕ) :
    ∃ b, b ≠ a ∧
      P d β⁻¹ ((morphism p)^[h] [a, b]) - P d β⁻¹ ((morphism p)^[h] [b, a]) ≠ 0 :=
  seed_ne_zero (inverse_base hβ).1 (inverse_base hβ).2 hd p a h

/-- Absolute convergence for every stream, without an algebraicity assumption. -/
theorem abs_summable [Finite A] (d : A → ℤ) (u : ℕ → A) (hβ : 1 < ‖β‖) :
    Summable (fun j : ℕ => ‖(d (u j) : ℂ) * β ^ (-((j + 1 : ℕ) : ℤ))‖) := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun a => ‖(d a : ℂ)‖)).bddAbove
  have hg := summable_geometric_of_lt_one (norm_nonneg _) (inverse_base hβ).1
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => ?_) ((hg.mul_right ‖β⁻¹‖).mul_left C)
  rw [zpow_neg, zpow_natCast, ← inv_pow, norm_mul, norm_pow, pow_succ]
  exact mul_le_mul_of_nonneg_right (hC (Set.mem_range_self (u j)))
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))

theorem series_summable [Finite A] (d : A → ℤ) (u : ℕ → A) (hβ : 1 < ‖β‖) :
    Summable (fun j : ℕ => (d (u j) : ℂ) * β ^ (-((j + 1 : ℕ) : ℤ))) :=
  (abs_summable d u hβ).of_norm

/-- Theorem 1.1 of the manuscript, proved in Main. Writing the period as `a :: tail`
expresses nonemptiness and chooses the correct initial letter. The prefix
condition has exactly one solution by `existsUnique_limitWord`. -/
@[expose] def MainStatement : Prop :=
  ∀ (A : Type*) [Fintype A] [DecidableEq A], 2 ≤ Fintype.card A →
    ∀ (a : A) (tail : List A), (∀ b, b ∈ a :: tail) →
      ∀ u : ℕ → A, IsLimitWord (a :: tail) a u →
        ∀ d : A → ℤ, Nonconstant d →
          ∀ β : ℂ, IsAlgebraic ℚ β → 1 < ‖β‖ →
            Summable (fun j : ℕ => ‖(d (u j) : ℂ) * β ^ (-((j + 1 : ℕ) : ℤ))‖) ∧
            Transcendental ℚ (∑' j : ℕ, (d (u j) : ℂ) * β ^ (-((j + 1 : ℕ) : ℤ)))

end

end Papers.periodic_ar_algebraic_transcendence

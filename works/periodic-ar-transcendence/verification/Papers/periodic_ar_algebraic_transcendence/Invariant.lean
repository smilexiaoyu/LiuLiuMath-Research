/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite-word evaluation (Section 4)

Words start at index zero. The recursion defining `P` is justified by the
indexed sum formula below. Identities involving `Z` explicitly require
positive lengths, so no division by zero is used in the argument.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence

public section

variable {A : Type*} (d : A → ℤ) (t : ℂ)

/-- The polynomial evaluated by Horner's rule from the first letter. -/
@[expose] def P : List A → ℂ
  | [] => 0
  | b :: w => (d b : ℂ) + t * P w

theorem P_eq_sum (w : List A) :
    P d t w = ∑ j : Fin w.length, (d (w.get j) : ℂ) * t ^ j.val := by
  induction w with
  | nil => simp [P]
  | cons b w ih =>
    change _ = ∑ j : Fin (w.length + 1), (d ((b :: w).get j) : ℂ) * t ^ j.val
    rw [P, ih, Fin.sum_univ_succ (n := w.length), Finset.mul_sum]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, pow_zero, mul_one,
      Fin.val_succ, List.getElem_cons_succ, pow_succ]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem P_append (X Y : List A) :
    P d t (X ++ Y) = P d t X + t ^ X.length * P d t Y := by
  induction X with
  | nil => simp [P]
  | cons b X ih =>
    rw [List.cons_append, P, ih, P, List.length_cons, pow_succ]
    ring

/-- Normalized evaluation, used only on nonempty words. -/
@[expose] def Z (w : List A) : ℂ := P d t w / (1 - t ^ w.length)

variable {t}

theorem denominator_ne_zero (ht : ‖t‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - t ^ m ≠ 0 := by
  have h : ‖t ^ m‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht hm.ne'
  refine sub_ne_zero.mpr fun he => ?_
  rw [← he, norm_one] at h
  exact (lt_irrefl _ h)

theorem multiplier_ne_zero (ht : ‖t‖ < 1) (ht0 : t ≠ 0)
    (m : ℕ) {n : ℕ} (hn : 0 < n) :
    t ^ m * (1 - t ^ n) / (1 - t ^ (m + n)) ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero m ht0) (denominator_ne_zero ht hn))
    (denominator_ne_zero ht (Nat.add_pos_right m hn))

theorem Z_append_sub (ht : ‖t‖ < 1) {X Y : List A}
    (hX : 0 < X.length) (hY : 0 < Y.length) :
    Z d t (X ++ Y) - Z d t X =
      t ^ X.length * (1 - t ^ Y.length) / (1 - t ^ (X.length + Y.length)) *
        (Z d t Y - Z d t X) := by
  have hx := denominator_ne_zero ht hX
  have hy := denominator_ne_zero ht hY
  have hxy := denominator_ne_zero ht (Nat.add_pos_left hX Y.length)
  unfold Z
  rw [P_append, List.length_append]
  field_simp
  rw [pow_add]
  ring

theorem P_commutator (ht : ‖t‖ < 1) {X Y : List A}
    (hX : 0 < X.length) (hY : 0 < Y.length) :
    P d t (X ++ Y) - P d t (Y ++ X) =
      (1 - t ^ X.length) * (1 - t ^ Y.length) * (Z d t X - Z d t Y) := by
  have hx := denominator_ne_zero ht hX
  have hy := denominator_ne_zero ht hY
  unfold Z
  rw [P_append, P_append]
  field_simp
  ring

end

end Papers.periodic_ar_algebraic_transcendence

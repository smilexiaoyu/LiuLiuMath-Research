/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Sparse.Alignment
public import Papers.periodic_ar_algebraic_transcendence.Sparse.Survivors
public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.FixedBaseTarget

/-!
# Normalized sums on the actual intervals

Removing the initial equal symbols changes no term. The sign comes
from subtracting the original stream from its shifted copy, and one
extra inverse base accounts for the exponent i + 1.
-/

namespace Papers.periodic_ar_algebraic_transcendence.Sparse

public section

open SymbolicDynamics.Substitution

open Finset

variable {A : Type*} {u : ℕ → A} {d : A → ℤ} {β : ℂ}

private theorem block_full {s b m : ℕ} (hm : 0 < m) :
    mismatchBlock (d ∘ u) β s b (b + m - 1) =
      β⁻¹ * discrepancy d β⁻¹ u s b m := by
  have hi : Icc b (b + m - 1) = Ico b (b + m) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [mismatchBlock, hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, discrepancy,
    Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦
    (((d ∘ u) (s + (b + j)) - (d ∘ u) (b + j) : ℤ) : ℂ) / β ^ (b + j + 1)) m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, Int.cast_sub, Nat.add_comm s, div_eq_mul_inv,
    pow_succ]
  ring

private theorem trim_block {s b : ℕ} (hb : b ≤ firstDiff u s b)
    (e : ℕ) :
    mismatchBlock (d ∘ u) β s (firstDiff u s b) e = mismatchBlock (d ∘ u) β s b e := by
  unfold mismatchBlock
  apply Finset.sum_subset
  · intro i hi
    exact mem_Icc.mpr ⟨hb.trans (mem_Icc.mp hi).1, (mem_Icc.mp hi).2⟩
  intro i hi hnot
  have hsame : u (s + i) = u i := by
    by_contra h
    have hle : firstDiff u s b ≤ i :=
      Nat.sInf_le (show i ∈ {j | b ≤ j ∧ u (s + j) ≠ u j} from ⟨(mem_Icc.mp hi).1, h⟩)
    exact hnot (mem_Icc.mpr ⟨hle, (mem_Icc.mp hi).2⟩)
  simp [hsame]

variable [DecidableEq A] {w : ℕ → Pair A} {a : A} {tail : List A} {N : ℕ}

/-- Exact absolute-position identity on a trimmed mismatch interval. -/
theorem Aligned.block_eq (h : Aligned a tail N u w) (d : A → ℤ) (β : ℂ)
    (n : ℕ) {k : ℕ} (hk : IsMismatch (w k)) :
    let s := displacement a tail N n
    let b := boundary (a :: tail) w n k
    mismatchBlock (d ∘ u) β s (firstDiff u s b) (lastPos (a :: tail) w n k) =
      β⁻¹ * (-(β⁻¹ ^ b) * evaluation (a :: tail) d β⁻¹ (n + 1) (w k)) := by
  dsimp only
  have hl := (h.first_bounds n hk).1
  have hb := (Nat.le_add_right _ _).trans hl
  have hp := width_pos (a :: tail) (n + 1) hk.1.1.1
  rw [trim_block hb _, lastPos, boundary_step, block_full hp]
  exact congrArg (β⁻¹ * ·) (discrepancy_eq d β⁻¹ (h.top n k) (h.bot n k)
    (width_eq_of_balanced hk.1.1 (a :: tail) (n + 1)).symm)

theorem Aligned.block_ne (h : Aligned a tail N u w) (ht : β⁻¹ ≠ 0)
    {n k : ℕ} (hk : IsMismatch (w k))
    (hne : evaluation (a :: tail) d β⁻¹ (n + 1) (w k) ≠ 0) :
    mismatchBlock (d ∘ u) β (displacement a tail N n)
      (firstDiff u (displacement a tail N n) (boundary (a :: tail) w n k))
      (lastPos (a :: tail) w n k) ≠ 0 := by
  rw [h.block_eq d β n hk]
  exact mul_ne_zero ht (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ht)) hne)

end

end Papers.periodic_ar_algebraic_transcendence.Sparse

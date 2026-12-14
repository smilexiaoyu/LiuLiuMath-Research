/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Words
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The finite matrix identities in Section 2

The paper puts counts in columns. The public `incidenceMatrix` in the
pinned PaperLib Basic file puts them in rows. Here the relationship is
proved using the defining count formulas, without importing PaperLib.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

variable {A : Type*} [DecidableEq A]

/-- Column `j` is the Parikh vector of the image of letter `j`. -/
@[expose] def incidence (p : List A) : Matrix A A ℤ :=
  Matrix.of fun i j => ((morphism p [j]).count i : ℤ)

/-- The elementary matrix is the identity with row `c` replaced by ones. -/
@[expose] def elementary (c : A) : Matrix A A ℤ :=
  (1 : Matrix A A ℤ).updateRow c (fun _ => 1)

theorem incidence_pos {p : List A} (hcov : ∀ b, b ∈ p) (i j : A) :
    0 < incidence p i j :=
  Int.natCast_pos.mpr (List.count_pos_iff.mpr
    (mem_morphism_of_mem_directive (hcov i) (w := [j]) Nat.one_pos))

theorem incidence_nil : incidence ([] : List A) = 1 := by
  ext i j
  by_cases e : j = i
  · subst j
    simp [incidence, morphism]
  · simp [incidence, morphism, List.count_singleton, e, Ne.symm e]

theorem elementary_apply (c i j : A) : elementary c i j = if i = j ∨ i = c then 1 else 0 := by
  by_cases h : i = c
  · subst i
    simp [elementary]
  · rw [elementary, Matrix.updateRow_ne h, Matrix.one_apply]
    simp [h]

variable [Fintype A]

theorem incidence_snoc (p : List A) (c : A) :
    incidence (p ++ [c]) = incidence p * elementary c := by
  ext i j
  rw [Matrix.mul_apply]
  change ((morphism (p ++ [c]) [j]).count i : ℤ) = _
  rw [morphism_snoc, L]
  by_cases hj : j = c
  · subst j
    simp [elementary_apply, incidence]
  · have he (k : A) : elementary c k j =
        (if k = c then 1 else 0) + (if k = j then 1 else 0) := by
      rw [elementary_apply]
      by_cases h : k = c
      · subst k
        simp [Ne.symm hj]
      · simp [h]
    rw [ite_eq_right hj, show [c, j] = [c] ++ [j] from rfl, morphism_append]
    simp [List.count_append, he, mul_add, Finset.sum_add_distrib, incidence]

theorem incidence_product (p : List A) : incidence p = (p.map elementary).prod := by
  induction p using List.reverseRecOn with
  | nil => exact incidence_nil
  | append_singleton p c ih => simp [incidence_snoc, ih]

/-- The row-count convention gives exactly the reversed transposed product. -/
theorem row_count_product (p : List A) :
    (Matrix.of fun i j => ((morphism p [i]).count j : ℤ)) =
      (p.reverse.map (fun c => (elementary c).transpose)).prod := by
  change (incidence p).transpose = _
  induction p using List.reverseRecOn with
  | nil => simp [incidence_nil]
  | append_singleton p c ih => simp [incidence_snoc, Matrix.transpose_mul, ih]

theorem elementary_det (c : A) : (elementary c).det = 1 := by
  have he : (∑ i : A, (1 : ℤ) • (1 : Matrix A A ℤ) i) = fun _ => (1 : ℤ) := by
    funext j
    rw [Finset.sum_apply]
    simp [Matrix.one_apply]
  have h := Matrix.det_updateRow_sum (1 : Matrix A A ℤ) c (fun _ => 1)
  rw [he, Matrix.det_one, one_smul] at h
  exact h

theorem incidence_det (p : List A) : (incidence p).det = 1 := by
  induction p using List.reverseRecOn with
  | nil => rw [incidence_nil, Matrix.det_one]
  | append_singleton p c ih => rw [incidence_snoc, Matrix.det_mul, ih, elementary_det, one_mul]

end

end Papers.periodic_ar_algebraic_transcendence

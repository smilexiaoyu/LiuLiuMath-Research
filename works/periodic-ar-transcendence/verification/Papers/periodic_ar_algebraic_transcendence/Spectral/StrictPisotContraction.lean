/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Spectral.BasicBridge

/-!
# Strict contraction on the AR hyperplane

The bilinear form with matrix `J - I` makes each elementary column matrix
self-adjoint. A positive vector for the reversed product thus gives a left
eigenform for the original product. On the kernel of the transported form,
the coordinate being updated is a weighted mean. Subtracting the minimum
weight from every weight gives a strict bound, even for complex coordinates.
-/

namespace Papers.periodic_ar_algebraic_transcendence.ARContraction

public section

open Matrix Finset
open scoped Matrix

noncomputable section

variable {A : Type*} [Fintype A]

/-- The bilinear form with matrix `J - I`, with real weights and complex argument. -/
@[expose] def pairing (μ : A → ℝ) (z : A → ℂ) : ℂ :=
  ((∑ i, μ i : ℝ) : ℂ) * (∑ i, z i) - ∑ i, (μ i : ℂ) * z i

theorem pairing_smul_left (r : ℝ) (μ : A → ℝ) (z : A → ℂ) :
    pairing (r • μ) z = (r : ℂ) * pairing μ z := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Complex.ofReal_mul,
    mul_assoc, mul_sub]

theorem pairing_smul_right (r : ℂ) (μ : A → ℝ) (z : A → ℂ) :
    pairing μ (r • z) = r * pairing μ z := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_sub]
  rw [mul_left_comm]
  congr 1
  simp only [Finset.mul_sum, mul_left_comm r]

/-- Strictness follows from positive weights on at least two coordinates.
The bound is valid even if all the coordinates are zero. -/
theorem sum_norm_lt (hcard : 2 ≤ Fintype.card A) {μ : A → ℝ} (hμ : ∀ i, 0 < μ i)
    {z : A → ℂ} (hz : pairing μ z = 0) {B : ℝ} (hB : 0 < B) (hb : ∀ i, ‖z i‖ ≤ B) :
    ‖∑ i, z i‖ < B := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j, _, hj⟩ := univ.exists_min_image μ univ_nonempty
  have hmin (i : A) : 0 ≤ μ i - μ j := sub_nonneg.mpr (hj i (mem_univ i))
  have hmass : (∑ i, (μ i - μ j)) < (∑ i, μ i) - μ j := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    have hc : (1 : ℝ) < Fintype.card A := by exact_mod_cast (show 1 < Fintype.card A by omega)
    exact sub_lt_sub_left (lt_mul_of_one_lt_left (hμ j) hc) _
  have hp := lt_of_le_of_lt (sum_nonneg fun i _ ↦ hmin i) hmass
  have he : (((∑ i, μ i) - μ j : ℝ) : ℂ) * (∑ i, z i) =
      ∑ i, ((μ i - μ j : ℝ) : ℂ) * z i := by
    rw [Complex.ofReal_sub, sub_mul, sub_eq_zero.mp hz]
    simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, Finset.mul_sum]
  apply lt_of_mul_lt_mul_left _ hp.le
  calc
    _ = ‖(((∑ i, μ i) - μ j : ℝ) : ℂ) * (∑ i, z i)‖ := by
      rw [norm_mul, Complex.norm_of_nonneg hp.le]
    _ ≤ ∑ i, ‖((μ i - μ j : ℝ) : ℂ) * z i‖ := by rw [he]; exact norm_sum_le _ _
    _ ≤ ∑ i, (μ i - μ j) * B := sum_le_sum fun i _ ↦ by
      rw [norm_mul, Complex.norm_of_nonneg (hmin i)]
      exact mul_le_mul_of_nonneg_left (hb i) (hmin i)
    _ < _ := by rw [← Finset.sum_mul]; exact mul_lt_mul_of_pos_right hmass hB

variable [DecidableEq A]

private def step {R : Type*} [AddCommGroup R] (a : A) (x : A → R) (i : A) : R :=
  x i + if i = a then (∑ j, x j) - x a else 0

private theorem step_eq {R : Type*} [AddCommGroup R] (a : A) (x : A → R) (i : A) :
    step a x i = if i = a then (∑ j, x j) else x i := by
  by_cases h : i = a <;> simp [step, h]

private theorem step_pos (a : A) {μ : A → ℝ} (hμ : ∀ i, 0 < μ i) (i : A) :
    0 < step a μ i := by
  rw [step_eq]
  split
  · exact sum_pos (fun j _ ↦ hμ j) ⟨a, mem_univ _⟩
  · exact hμ i

private theorem pairing_step (a : A) (μ : A → ℝ) (z : A → ℂ) :
    pairing (step a μ) z = pairing μ (step a z) := by
  simp only [pairing, step, Complex.ofReal_add, Complex.ofReal_sub, apply_ite Complex.ofReal,
    Complex.ofReal_zero, add_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

private theorem elementary_mulVec {R : Type*} [CommRing R] (a : A) (x : A → R) :
    (elementary a).map (Int.cast : ℤ → R) *ᵥ x = step a x := by
  funext i
  rw [step_eq]
  by_cases h : i = a
  · simp [mulVec, dotProduct, elementary_apply, h]
  · simp [mulVec, dotProduct, elementary_apply, h, ite_mul]

private theorem cons_mulVec {R : Type*} [CommRing R] (a : A) (p : List A) (x : A → R) :
    (incidence (a :: p)).map (Int.cast : ℤ → R) *ᵥ x =
      step a ((incidence p).map (Int.cast : ℤ → R) *ᵥ x) := by
  have he : incidence (a :: p) = elementary a * incidence p := by
    simp only [incidence_product, List.map_cons, List.prod_cons]
  rw [he, ← elementary_mulVec, mulVec_mulVec]
  exact congrArg (fun M : Matrix A A R ↦ M *ᵥ x) (Matrix.map_mul (f := Int.castRingHom R))

private theorem rev_cons_mulVec (a : A) (p : List A) (μ : A → ℝ) :
    (incidence (a :: p).reverse).map (Int.cast : ℤ → ℝ) *ᵥ μ =
      (incidence p.reverse).map (Int.cast : ℤ → ℝ) *ᵥ step a μ := by
  rw [List.reverse_cons, incidence_snoc, ← elementary_mulVec, mulVec_mulVec]
  exact congrArg (fun M : Matrix A A ℝ ↦ M *ᵥ μ) (Matrix.map_mul (f := Int.castRingHom ℝ))

/-- The reversed directive acts on the weights, while the original directive
acts on the complex coordinates. -/
theorem pairing_reverse (p : List A) (μ : A → ℝ) (z : A → ℂ) :
    pairing ((incidence p.reverse).map (Int.cast : ℤ → ℝ) *ᵥ μ) z =
      pairing μ ((incidence p).map (Int.cast : ℤ → ℂ) *ᵥ z) := by
  induction p generalizing μ with
  | nil => simp [incidence_nil]
  | cons a p ih => rw [rev_cons_mulVec, cons_mulVec, ih, pairing_step]

private theorem contraction (hcard : 2 ≤ Fintype.card A) (p : List A)
    {μ : A → ℝ} (hμ : ∀ i, 0 < μ i) {z : A → ℂ}
    (hz : pairing ((incidence p.reverse).map (Int.cast : ℤ → ℝ) *ᵥ μ) z = 0)
    {B : ℝ} (hB : 0 < B) (hb : ∀ i, ‖z i‖ ≤ B) (i : A) :
    ‖((incidence p).map (Int.cast : ℤ → ℂ) *ᵥ z) i‖ ≤ B ∧
      (i ∈ p → ‖((incidence p).map (Int.cast : ℤ → ℂ) *ᵥ z) i‖ < B) := by
  induction p generalizing μ i with
  | nil => simpa [incidence_nil] using hb i
  | cons a p ih =>
    rw [rev_cons_mulVec] at hz
    have ht := ih (step_pos a hμ) hz
    rw [cons_mulVec, step_eq]
    by_cases h : i = a
    · rw [ite_eq_left h]
      rw [pairing_reverse] at hz
      have hlt := sum_norm_lt hcard (step_pos a hμ) hz hB (fun j ↦ (ht j).1)
      exact ⟨hlt.le, fun _ ↦ hlt⟩
    · rw [ite_eq_right h]
      exact ⟨(ht i).1, fun hi ↦ (ht i).2 ((List.mem_cons.mp hi).resolve_left h)⟩

/-- Every complex eigenvalue different from the reversed positive eigenvalue
lies strictly inside the unit disk. -/
theorem norm_eigenvalue_lt_one (hcard : 2 ≤ Fintype.card A) {p : List A}
    (hcov : ∀ i, i ∈ p) {μ : A → ℝ} (hμ : ∀ i, 0 < μ i) {r : ℝ}
    (hr : (incidence p.reverse).map (Int.cast : ℤ → ℝ) *ᵥ μ = r • μ)
    {z : A → ℂ} (hz : z ≠ 0) {t : ℂ}
    (ht : (incidence p).map (Int.cast : ℤ → ℂ) *ᵥ z = t • z) (hne : t ≠ (r : ℂ)) :
    ‖t‖ < 1 := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  have he := pairing_reverse p μ z
  rw [hr, ht, pairing_smul_left, pairing_smul_right] at he
  have hzero : pairing μ z = 0 := (mul_eq_mul_right_iff.mp he).resolve_left hne.symm
  have hp : pairing ((incidence p.reverse).map (Int.cast : ℤ → ℝ) *ᵥ μ) z = 0 := by
    rw [hr, pairing_smul_left, hzero, mul_zero]
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun j ↦ ‖z j‖) univ_nonempty
  have hb (j : A) := hi j (mem_univ j)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  have hB : 0 < ‖z i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hj) (hb j)
  have hlt := (contraction hcard p hμ hp hB hb i).2 (hcov i)
  rw [ht, Pi.smul_apply, smul_eq_mul, norm_mul] at hlt
  exact lt_of_mul_lt_mul_right (by simpa only [one_mul] using hlt) hB.le

end

end

end Papers.periodic_ar_algebraic_transcendence.ARContraction

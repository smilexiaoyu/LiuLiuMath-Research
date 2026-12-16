import RauzyNonball.ModelConvergence
import Mathlib.LinearAlgebra.Determinant

/-! The exact signed determinant and the volume factor on the faithful quotient plane. -/

noncomputable section
namespace RauzyNonball
open Finset
open scoped BigOperators

theorem Markov.det_transition {p : ℕ} (b : Fin (p+1) → ℝ) :
    LinearMap.det (Markov.transition b) = (-1 : ℝ)^p * b 0 := by
  let A := LinearMap.toMatrix' (Markov.transition b)
  have ha (i j : Fin (p+1)) : A i j = Markov.transition b (Markov.axis j) i := by
    rw [show A i j = Markov.transition b (Pi.single j 1) i from rfl]
    have h : Pi.single j (1:ℝ) = Markov.axis j := by
      funext l; simp [Pi.single_apply, Markov.axis, eq_comm]
    rw [h]
  have hzero (j : Fin p) : A 0 j.castSucc = 0 := by
    rw [ha, Markov.transition_axis_castSucc]
    simp [Markov.axis,(Fin.succ_ne_zero j).symm]
  have hlast : A 0 (Fin.last p) = b 0 := by simp [ha, Markov.axis]
  have hminor : A.submatrix Fin.succ (Fin.last p).succAbove = 1 := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_last, ha, Markov.transition_axis_castSucc]
    simp [Markov.axis, Matrix.one_apply]
  change LinearMap.det (Markov.transition b) = _
  rw [← LinearMap.det_toMatrix' (Markov.transition b)]
  change A.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
  rw [Fin.succAbove_last] at hminor
  simp [hzero,hlast,hminor]

/-- The stochastic extension induces the identity on the quotient by the sum-zero plane. -/
theorem det_H_succ (p : ℕ) :
    LinearMap.det (H (p+1)).toLinearMap = (-1 : ℝ)^p * rho (p+1) := by
  let W := sumZero (p+1)
  let b := perronVector (p+1)
  let T := Markov.transition b
  have hs : ∑ i, b i = 1 := sum_perronVector (Nat.succ_pos p)
  have hw : W ≤ W.comap T := by
    intro x hx
    change ∑ i, T x i = 0
    exact (Markov.transition_sum b x hs).trans hx
  have hquot : W.mapQ W T hw = 1 := by
    apply LinearMap.ext; intro y
    obtain ⟨x,rfl⟩ := W.mkQ_surjective y
    change Submodule.Quotient.mk (T x) = (Submodule.Quotient.mk x : (Fin (p+1) → ℝ) ⧸ W)
    apply (Submodule.Quotient.eq W).mpr
    change ∑ i, (T x i - x i) = 0
    rw [Finset.sum_sub_distrib, Markov.transition_sum b x hs, sub_self]
  have hres : T.restrict hw = (H (p+1)).toLinearMap := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    exact (H_eq_transition x).symm
  have hdet := LinearMap.det_eq_det_mul_det W T hw
  rw [hquot,hres,map_one,mul_one] at hdet
  rw [← hdet, Markov.det_transition]
  simp [b, perronVector]

theorem abs_det_H {n : ℕ} (hn : 0 < n) : |LinearMap.det (H n).toLinearMap| = rho n := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [det_H_succ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (rho_spec (Nat.succ_pos p)).1]

#print axioms Markov.det_transition
#print axioms det_H_succ
#print axioms abs_det_H
end RauzyNonball

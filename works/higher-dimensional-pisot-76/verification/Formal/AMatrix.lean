import AConcrete
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic

noncomputable section
open Polynomial Set Matrix
namespace Aperiodic76.Concrete

def incidencePolynomial : ℤ[X] := X ^ 4 - 2 * X ^ 3 - 7 * X ^ 2 - 2 * X + 1

theorem incidencePolynomial_natDegree : incidencePolynomial.natDegree = 4 := by
  unfold incidencePolynomial
  compute_degree <;> norm_num

theorem incidencePolynomial_coeff (n : ℕ) :
    incidencePolynomial.coeff n =
      (if n = 4 then 1 else 0) - (if n = 3 then 2 else 0) -
      (if n = 2 then 7 else 0) - (if n = 1 then 2 else 0) +
      (if n = 0 then 1 else 0) := by
  simp [incidencePolynomial, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one,
    Polynomial.coeff_mul, mul_ite, eq_comm]

theorem incidencePolynomial_monic : incidencePolynomial.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 4 incidencePolynomial_natDegree.le
  norm_num [incidencePolynomial_coeff]

private theorem int_mul_one_sign {a b : ℤ} (h : a * b = 1) :
    (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  have hb : IsUnit b := ⟨⟨b, a, by nlinarith, h⟩, rfl⟩
  have ha := Int.isUnit_iff_abs_eq.mp hb
  by_cases hpos : 0 ≤ b
  · rw [abs_of_nonneg hpos] at ha
    left
    constructor
    · simpa [ha] using h
    · exact ha
  · rw [abs_of_nonpos (le_of_not_ge hpos)] at ha
    have hb1 : b = -1 := by linarith
    right
    constructor
    · rw [hb1] at h
      linarith
    · exact hb1

private theorem integer_sq_ne_ten (a : ℤ) : a ^ 2 ≠ 10 := by
  intro h
  have hlo : -4 < a := by nlinarith [sq_nonneg (a + 4)]
  have hhi : a < 4 := by nlinarith [sq_nonneg (a - 4)]
  interval_cases a <;> norm_num at h

theorem incidencePolynomial_irreducible : Irreducible incidencePolynomial := by
  apply incidencePolynomial_monic.irreducible_iff_natDegree'.2
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg Polynomial.natDegree h
    simp [incidencePolynomial_natDegree] at this
  · intro f g hf hg hfg hdeg
    have hgdeg : g.natDegree = 1 ∨ g.natDegree = 2 := by
      simp only [Finset.mem_Ioc, incidencePolynomial_natDegree] at hdeg
      omega
    have hzero : f.coeff 0 * g.coeff 0 = 1 := by
      have hh := congrArg (fun p : ℤ[X] => p.coeff 0) hfg
      simpa [Polynomial.mul_coeff_zero, incidencePolynomial_coeff] using hh
    rcases hgdeg with hgdeg | hgdeg
    · have hroot : incidencePolynomial.eval (-g.coeff 0) = 0 := by
        rw [← hfg, Polynomial.eval_mul, hg.eq_X_add_C hgdeg]
        simp
      rcases int_mul_one_sign hzero with ⟨_, hg0⟩ | ⟨_, hg0⟩ <;>
        norm_num [hg0, incidencePolynomial] at hroot
    · have hfdeg : f.natDegree = 2 := by
        have hsum := hf.natDegree_mul hg
        rw [hfg, incidencePolynomial_natDegree, hgdeg] at hsum
        omega
      have hf2 : f.coeff 2 = 1 := by simpa [hfdeg] using hf.coeff_natDegree
      have hg2 : g.coeff 2 = 1 := by simpa [hgdeg] using hg.coeff_natDegree
      have hone : f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 = -2 := by
        have hh := congrArg (fun p : ℤ[X] => p.coeff 1) hfg
        simpa [Polynomial.mul_coeff_one, incidencePolynomial_coeff, add_comm] using hh
      have htwo : f.coeff 0 + f.coeff 1 * g.coeff 1 + g.coeff 0 = -7 := by
        have hh := congrArg (fun p : ℤ[X] => p.coeff 2) hfg
        rw [Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hh
        norm_num [Finset.sum_range_succ, hf2, hg2, incidencePolynomial_coeff] at hh
        linarith
      have hthree : f.coeff 1 + g.coeff 1 = -2 := by
        have hh := hf.nextCoeff_mul hg
        rw [hfg] at hh
        simpa [Polynomial.nextCoeff, hfdeg, hgdeg,
          incidencePolynomial_natDegree, incidencePolynomial_coeff] using hh.symm
      rcases int_mul_one_sign hzero with ⟨hf0, hg0⟩ | ⟨hf0, hg0⟩
      · apply integer_sq_ne_ten (f.coeff 1 + 1)
        rw [hf0, hg0] at htwo
        have hh := congrArg (fun t : ℤ => f.coeff 1 * t) hthree
        nlinarith [hh]
      · rw [hf0, hg0] at hone
        linarith

theorem incidencePolynomial_irreducible_rat :
    Irreducible (incidencePolynomial.map (Int.castRingHom ℚ)) := by
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    incidencePolynomial_monic.isPrimitive).mp incidencePolynomial_irreducible

def countMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2,2,1,1; 2,0,1,0; 1,1,0,0; 1,0,0,0]

theorem countMatrix_charpoly : countMatrix.charpoly = incidencePolynomial := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  norm_num [Matrix.charmatrix, countMatrix, Fin.sum_univ_succ,
    Matrix.det_fin_three, incidencePolynomial, Fin.succAbove, Matrix.diagonal]
  ring

def labelEquiv : Label ≃ Fin 4 := finProdFinEquiv

theorem incidence_countMatrix (K : Label → Set P) :
    incidence (rule K) = countMatrix.submatrix labelEquiv labelEquiv := by
  classical
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [incidence, rule, digits, hDigits, vDigits, digitMap, point, eval,
      countMatrix, Matrix.submatrix, labelEquiv, finProdFinEquiv,
      Complex.ext_iff, alpha_ne_zero, beta_ne_zero, Finset.filter_insert,
      Finset.filter_singleton, Finset.product_eq_biUnion, Finset.biUnion_insert,
      Finset.card_insert_of_notMem]

theorem incidence_charpoly (K : Label → Set P) :
    (incidence (rule K)).charpoly = incidencePolynomial := by
  rw [incidence_countMatrix]
  exact (Matrix.charpoly_reindex labelEquiv.symm countMatrix).trans countMatrix_charpoly

theorem incidence_charpoly_irreducible_rat (K : Label → Set P) :
    Irreducible ((incidence (rule K)).charpoly.map (Int.castRingHom ℚ)) := by
  rw [incidence_charpoly]
  exact incidencePolynomial_irreducible_rat

#print axioms incidencePolynomial_irreducible_rat
#print axioms countMatrix_charpoly
#print axioms incidence_charpoly_irreducible_rat

end Aperiodic76.Concrete

import AConcrete
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Algebra.Polynomial.RingDivision

/-! The actual real expansion has two displayed one-dimensional Jordan blocks.
Every algebraic conjugate and every positive block multiplicity are quantified.
No conjugacy family or simple-spectrum hypothesis is added to the construction.
-/
noncomputable section
open Polynomial Matrix
namespace Aperiodic76.Concrete

def realCoordinates : P ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.re, p.im]
  invFun f := point (f 0) (f 1)
  left_inv p := by apply Complex.ext <;> rfl
  right_inv f := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' a p := by funext i; fin_cases i <;> simp

def expansionMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then alpha else beta)

/-- Coordinates of the actual expansion from the actual child-map definition. -/
theorem expansion_coordinates (p : P) :
    realCoordinates (expansion p) = expansionMatrix *ᵥ realCoordinates p := by
  funext i
  rw [expansionMatrix, Matrix.mulVec_diagonal]
  fin_cases i <;> rfl

theorem expansion_charpoly :
    expansionMatrix.charpoly = (X - C alpha) * (X - C beta) := by
  rw [expansionMatrix, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  simp

theorem expansion_root_iff (z : ℂ) :
    (expansionMatrix.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ↔
      z = (alpha : ℂ) ∨ z = (beta : ℂ) := by
  rw [expansion_charpoly, IsRoot.def]
  simp [sub_eq_zero]

theorem expansion_expansive (z : ℂ)
    (hz : (expansionMatrix.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) : 1 < ‖z‖ := by
  rcases (expansion_root_iff z).mp hz with rfl | rfl
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos alpha_pos] using one_lt_alpha
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos beta_pos] using one_lt_beta

def jordanBlocks (i : Fin 2) : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ => if i = 0 then alpha else beta

def jordanIndex : Fin 1 × Fin 2 ≃ Fin 2 := Equiv.uniqueProd (Fin 2) (Fin 1)

theorem jordan_presentation :
    expansionMatrix = Matrix.reindex jordanIndex jordanIndex
      (Matrix.blockDiagonal jordanBlocks) := by
  ext i j
  change expansionMatrix i j =
    Matrix.blockDiagonal jordanBlocks ((0 : Fin 1), i) ((0 : Fin 1), j)
  rw [expansionMatrix, Matrix.diagonal_apply, Matrix.blockDiagonal_apply']
  rfl

/-- Count the eigenvalue and the actual cardinality of each displayed block. -/
def blockMultiplicity (z : ℂ) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin 2 =>
    (jordanBlocks i 0 0 : ℂ) = z ∧ Fintype.card (Fin 1) = r).card

private def quadraticZ (k : ℤ) : ℤ[X] := X ^ 2 - C k * X - 1

private theorem quadraticZ_monic (k : ℤ) : (quadraticZ k).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 2
  · unfold quadraticZ
    compute_degree <;> norm_num
  · simp only [quadraticZ, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
    norm_num

theorem alpha_integral : IsIntegral ℤ (alpha : ℂ) := by
  refine ⟨quadraticZ 2, quadraticZ_monic 2, ?_⟩
  have h : (alpha : ℂ) ^ 2 - 2 * (alpha : ℂ) - 1 = 0 := by
    exact_mod_cast (show alpha ^ 2 - 2 * alpha - 1 = 0 by nlinarith [alpha_sq])
  simpa [quadraticZ] using h

theorem beta_integral : IsIntegral ℤ (beta : ℂ) := by
  refine ⟨quadraticZ 1, quadraticZ_monic 1, ?_⟩
  have h : (beta : ℂ) ^ 2 - (beta : ℂ) - 1 = 0 := by
    exact_mod_cast (show beta ^ 2 - beta - 1 = 0 by nlinarith [beta_sq])
  simpa [quadraticZ] using h

theorem alpha_conjugate {w : ℂ} (hw : IsConjRoot ℚ (alpha : ℂ) w) :
    w = (alpha : ℂ) ∨ w = (alphaStar : ℂ) := by
  let q : ℚ[X] := X ^ 2 - C 2 * X - 1
  have hq : aeval (alpha : ℂ) q = 0 := by
    have h : (alpha : ℂ) ^ 2 - 2 * (alpha : ℂ) - 1 = 0 := by
      exact_mod_cast (show alpha ^ 2 - 2 * alpha - 1 = 0 by nlinarith [alpha_sq])
    simpa [q] using h
  obtain ⟨g, hg⟩ := minpoly.dvd ℚ (alpha : ℂ) hq
  have he : aeval w q = 0 := by rw [hg, map_mul, hw.aeval_eq_zero, zero_mul]
  have hroot : w ^ 2 - 2 * w - 1 = 0 := by simpa [q] using he
  have hsum : (alpha : ℂ) + (alphaStar : ℂ) = 2 := by
    exact_mod_cast (show alpha + alphaStar = 2 by dsimp [alphaStar]; ring)
  have hprod : (alpha : ℂ) * (alphaStar : ℂ) = -1 := by
    exact_mod_cast alpha_mul_alphaStar
  have hf : (w - (alpha : ℂ)) * (w - (alphaStar : ℂ)) = 0 := by
    linear_combination hroot - w * hsum + hprod
  simpa [sub_eq_zero] using mul_eq_zero.mp hf

theorem beta_conjugate {w : ℂ} (hw : IsConjRoot ℚ (beta : ℂ) w) :
    w = (beta : ℂ) ∨ w = (betaStar : ℂ) := by
  let q : ℚ[X] := X ^ 2 - X - 1
  have hq : aeval (beta : ℂ) q = 0 := by
    have h : (beta : ℂ) ^ 2 - (beta : ℂ) - 1 = 0 := by
      exact_mod_cast (show beta ^ 2 - beta - 1 = 0 by nlinarith [beta_sq])
    simpa [q] using h
  obtain ⟨g, hg⟩ := minpoly.dvd ℚ (beta : ℂ) hq
  have he : aeval w q = 0 := by rw [hg, map_mul, hw.aeval_eq_zero, zero_mul]
  have hroot : w ^ 2 - w - 1 = 0 := by simpa [q] using he
  have hsum : (beta : ℂ) + (betaStar : ℂ) = 1 := by
    exact_mod_cast (show beta + betaStar = 1 by dsimp [betaStar]; ring)
  have hprod : (beta : ℂ) * (betaStar : ℂ) = -1 := by
    exact_mod_cast beta_mul_betaStar
  have hf : (w - (beta : ℂ)) * (w - (betaStar : ℂ)) = 0 := by
    linear_combination hroot - w * hsum + hprod
  simpa [sub_eq_zero] using mul_eq_zero.mp hf

theorem alpha_conjugate_outside {w : ℂ}
    (hw : IsConjRoot ℚ (alpha : ℂ) w) (hwn : 1 ≤ ‖w‖) : w = (alpha : ℂ) := by
  rcases alpha_conjugate hw with h | h
  · exact h
  · rw [h, Complex.norm_real, Real.norm_eq_abs] at hwn
    linarith [abs_alphaStar_lt_one]

theorem beta_conjugate_outside {w : ℂ}
    (hw : IsConjRoot ℚ (beta : ℂ) w) (hwn : 1 ≤ ‖w‖) : w = (beta : ℂ) := by
  rcases beta_conjugate hw with h | h
  · exact h
  · rw [h, Complex.norm_real, Real.norm_eq_abs] at hwn
    linarith [abs_betaStar_lt_one]

/-- The complete Jordan-size and multiplicity requirement of §7.1 for this
actual physical expansion, quantified over all complex conjugates and sizes. -/
theorem jordan_pisot (z : ℂ) (r : ℕ) (hz : 0 < blockMultiplicity z r) :
    IsIntegral ℤ z ∧ ∀ w : ℂ, IsConjRoot ℚ z w → 1 ≤ ‖w‖ →
      blockMultiplicity w r = blockMultiplicity z r := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hz
  have he := (Finset.mem_filter.mp hi).2
  fin_cases i
  · have hz0 : z = (alpha : ℂ) := by simpa [jordanBlocks] using he.1.symm
    subst z
    exact ⟨alpha_integral, fun w hw hwn => by rw [alpha_conjugate_outside hw hwn]⟩
  · have hz0 : z = (beta : ℂ) := by simpa [jordanBlocks] using he.1.symm
    subst z
    exact ⟨beta_integral, fun w hw hwn => by rw [beta_conjugate_outside hw hwn]⟩

#print axioms expansion_coordinates
#print axioms expansion_expansive
#print axioms jordan_presentation
#print axioms jordan_pisot

end Aperiodic76.Concrete

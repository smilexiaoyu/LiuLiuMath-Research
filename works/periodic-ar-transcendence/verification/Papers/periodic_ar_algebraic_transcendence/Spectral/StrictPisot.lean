/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Spectral.StrictPisotContraction
import Papers.periodic_ar_algebraic_transcendence.Spectral.PisotIrreducible

/-!
# Strict Pisot property of every covering AR period

Positivity supplies a simple Perron root greater than one. The contraction
estimate applied to the Perron vector itself identifies the root from the
reversed product. The argument works on an arbitrary finite alphabet.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

open Matrix Finset
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [Fintype A] in
private theorem real_incidence_positive {p : List A} (hcov : ∀ i, i ∈ p) :
    ((incidence p).map (Int.cast : ℤ → ℝ)).IsStrictlyPositive := by
  intro i j
  change (0 : ℝ) < (incidence p i j : ℝ)
  exact_mod_cast incidence_pos hcov i j

omit [DecidableEq A] in
private theorem complex_eigenvector {M : Matrix A A ℤ} {x : A → ℝ} {r : ℝ}
    (hx : M.map (Int.cast : ℤ → ℝ) *ᵥ x = r • x) :
    M.map (Int.cast : ℤ → ℂ) *ᵥ (fun i ↦ (x i : ℂ)) =
      (r : ℂ) • (fun i ↦ (x i : ℂ)) := by
  funext i
  simpa only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast] using
    congrArg Complex.ofReal (congrFun hx i)

/-- The column incidence of a covering AR period is a strict Pisot matrix. -/
theorem incidence_isPisotMatrix (hcard : 2 ≤ Fintype.card A) {p : List A}
    (hcov : ∀ i, i ∈ p) : (incidence p).IsPisotMatrix := by
  let : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  let M := (incidence p).map (Int.cast : ℤ → ℝ)
  have hprim : M.IsPrimitive := (real_incidence_positive hcov).isPrimitive
  have hirr := hprim.isIrreducible
  have hs (i : A) : 1 < ∑ j, M i j := by
    calc
      (1 : ℝ) < Fintype.card A := by exact_mod_cast (show 1 < Fintype.card A by omega)
      _ = ∑ _j : A, (1 : ℝ) := by simp
      _ ≤ ∑ j, M i j := sum_le_sum fun j _ ↦ by
        change (1 : ℝ) ≤ (incidence p i j : ℝ)
        exact_mod_cast Int.add_one_le_of_lt (incidence_pos hcov i j)
  have hroot := hirr.lt_perronRoot_of_le_rowSum_of_exists_lt (fun i ↦ (hs i).le)
    ⟨Classical.arbitrary A, hs _⟩
  obtain ⟨x, _, _, hx, _, _, he, _⟩ := exists_perronProjection_of_isPrimitive hprim
  refine ⟨M.perronRoot, hroot, hirr.rootMultiplicity_charpoly_eq_one hx he, ?_⟩
  have hrev : ∀ i, i ∈ p.reverse := fun i ↦ List.mem_reverse.mpr (hcov i)
  obtain ⟨r, _, μ, hμ, hr⟩ :=
    (real_incidence_positive hrev).isPrimitive.isIrreducible.exists_mulVec_eq_smul
  have heq : (M.perronRoot : ℂ) = (r : ℂ) := by
    by_contra hne
    have hn : (fun i ↦ (x i : ℂ)) ≠ 0 := by
      intro h
      have hz : (x (Classical.arbitrary A) : ℂ) = 0 := congrFun h _
      exact (hx _).ne' (Complex.ofReal_eq_zero.mp hz)
    have hlt := ARContraction.norm_eigenvalue_lt_one hcard hcov hμ hr hn
      (complex_eigenvector he) hne
    rw [Complex.norm_of_nonneg (zero_lt_one.trans hroot).le] at hlt
    exact hroot.not_ge hlt.le
  intro t ht hne
  let N := (incidence p).map (Int.cast : ℤ → ℂ)
  have ht' : Module.End.HasEigenvalue N.toLin' t := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin']
    exact (Polynomial.mem_roots N.charpoly_monic.ne_zero).mp ht
  obtain ⟨z, hz⟩ := ht'.exists_hasEigenvector
  exact ARContraction.norm_eigenvalue_lt_one hcard hcov hμ hr hz.2
    (show N *ᵥ z = t • z from hz.apply_eq_smul) (heq ▸ hne)

/-- The same strict Pisot property in PaperLib's row convention. -/
theorem arSubstitution_isPisotMatrix (hcard : 2 ≤ Fintype.card A) {p : List A}
    (hcov : ∀ i, i ∈ p) :
    ((SymbolicDynamics.Substitution.incidenceMatrix (arSubstitution p)).map
      (Nat.cast : ℕ → ℤ)).IsPisotMatrix := by
  rw [incidenceMatrix_int_arSubstitution]
  obtain ⟨r, hr, hs, ht⟩ := incidence_isPisotMatrix hcard hcov
  refine ⟨r, hr, ?_, ?_⟩
  · change ((incidence p).map (Int.cast : ℤ → ℝ))ᵀ.charpoly.rootMultiplicity r = 1
    rwa [charpoly_transpose]
  · change ∀ z ∈ ((incidence p).map (Int.cast : ℤ → ℂ))ᵀ.charpoly.roots,
      z ≠ (r : ℂ) → ‖z‖ < 1
    rwa [charpoly_transpose]

/-- The exact irreducible Pisot predicate for the AR substitution. -/
theorem arSubstitution_isIrreduciblePisot (hcard : 2 ≤ Fintype.card A) {p : List A}
    (hcov : ∀ i, i ∈ p) :
    SymbolicDynamics.Substitution.IsIrreduciblePisot (arSubstitution p) := by
  have hP := arSubstitution_isPisotMatrix hcard hcov
  refine ⟨arSubstitution_isNonErasing p, ?_, hP⟩
  have hirr := irreducible_charpoly_of_isPisotMatrix _ hP (by
    rw [arSubstitution_incidence_det]; exact one_ne_zero)
  simpa only [Matrix.map_map, Function.comp_def, Int.cast_natCast] using hirr

end

end Papers.periodic_ar_algebraic_transcendence

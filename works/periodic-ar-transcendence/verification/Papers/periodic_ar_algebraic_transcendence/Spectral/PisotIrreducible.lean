/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotMatrix
public import TauCeti.NumberTheory.Height.House
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# A nonsingular strict Pisot integer matrix has irreducible characteristic polynomial

The algebraic step after the Avila--Delecroix estimate is independent of AR
substitutions. Every nonconstant rational divisor has an algebraic-integer root.
Its house is attained by a conjugate of modulus at least one; that conjugate
must be the exceptional root. A factorization would therefore place that root
in both factors, contradicting its multiplicity one.

The independent AR strict Pisot estimate is proved in Spectral.StrictPisot.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

open Polynomial

/-- Every nonconstant monic rational divisor contains the exceptional root.
The nonzero constant term excludes the algebraic integer zero. -/
theorem aeval_exceptional_eq_zero_of_monic_dvd
    {p : ℤ[X]} (hp : p.Monic) (hp0 : p.coeff 0 ≠ 0) {β : ℂ}
    (hcontract : ∀ z : ℂ, aeval z p = 0 → z ≠ β → ‖z‖ < 1)
    {q : ℚ[X]} (hq : q.Monic) (hq1 : q ≠ 1)
    (hqp : q ∣ p.map (algebraMap ℤ ℚ)) : aeval β q = 0 := by
  have hdeg : q.degree ≠ 0 := by
    intro h
    exact hq1 (hq.degree_le_zero_iff_eq_one.mp h.le)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q hdeg
  have eval_p_of_eval_q (w : ℂ) (hw : aeval w q = 0) : aeval w p = 0 := by
    obtain ⟨r, hr⟩ := hqp
    have h : aeval w (p.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hr, map_mul, hw, zero_mul]
    simpa only [aeval_map_algebraMap] using h
  have hpz := eval_p_of_eval_q z hz
  have hint : IsIntegral ℤ z := ⟨p, hp, by simpa only [aeval_def] using hpz⟩
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    have hc : (p.coeff 0 : ℂ) = 0 := by simpa [aeval_def] using hpz
    exact hp0 (by exact_mod_cast hc)
  have hrat : IsIntegral ℚ z := hint.tower_top
  obtain ⟨γ, hγ, hγnorm⟩ := TauCeti.exists_mem_rootSet_norm_eq_house hrat.isAlgebraic
  have hγmin : aeval γ (minpoly ℚ z) = 0 :=
    (mem_rootSet_of_ne (minpoly.ne_zero hrat)).mp hγ
  have hqγ : aeval γ q = 0 := by
    obtain ⟨r, hr⟩ := minpoly.dvd ℚ z hz
    rw [hr, map_mul, hγmin, zero_mul]
  have hγβ : γ = β := by
    by_contra hne
    have hlt := hcontract γ (eval_p_of_eval_q γ hqγ) hne
    have hge : 1 ≤ ‖γ‖ := by
      rw [hγnorm]
      exact TauCeti.one_le_house hint hz0
    exact (not_lt_of_ge hge) hlt
  simpa only [hγβ] using hqγ

/-- A monic integer polynomial with nonzero constant term and a simple
exceptional root is irreducible over `ℚ` if every other complex root contracts.
The exceptional root's multiplicity-one hypothesis is essential. -/
theorem irreducible_map_rat_of_simple_root_and_contracting_roots
    {p : ℤ[X]} (hp : p.Monic) (hp0 : p.coeff 0 ≠ 0) {β : ℂ}
    (hsimple : (p.map (algebraMap ℤ ℂ)).rootMultiplicity β = 1)
    (hcontract : ∀ z : ℂ, aeval z p = 0 → z ≠ β → ‖z‖ < 1) :
    Irreducible (p.map (algebraMap ℤ ℚ)) := by
  have hmap : (p.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) =
      p.map (algebraMap ℤ ℂ) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
  have hne1 : p.map (algebraMap ℤ ℚ) ≠ 1 := by
    intro h
    have hc : p.map (algebraMap ℤ ℂ) = 1 := by
      rw [← hmap, h, Polynomial.map_one]
    have hzero : (p.map (algebraMap ℤ ℂ)).rootMultiplicity β = 0 :=
      rootMultiplicity_eq_zero (by rw [hc]; simp [IsRoot.def])
    omega
  refine (irreducible_of_monic (hp.map _) hne1).mpr ?_
  intro f g hf hg hfg
  by_cases hf1 : f = 1
  · exact Or.inl hf1
  by_cases hg1 : g = 1
  · exact Or.inr hg1
  exfalso
  have hfb := aeval_exceptional_eq_zero_of_monic_dvd hp hp0 hcontract hf hf1
    (show f ∣ p.map (algebraMap ℤ ℚ) from ⟨g, hfg.symm⟩)
  have hgb := aeval_exceptional_eq_zero_of_monic_dvd hp hp0 hcontract hg hg1
    (show g ∣ p.map (algebraMap ℤ ℚ) from ⟨f, by simpa only [mul_comm] using hfg.symm⟩)
  have hfpos : 0 < (f.map (algebraMap ℚ ℂ)).rootMultiplicity β :=
    (rootMultiplicity_pos (hf.map (algebraMap ℚ ℂ)).ne_zero).mpr
      (by simpa only [IsRoot.def, eval_map, aeval_def] using hfb)
  have hgpos : 0 < (g.map (algebraMap ℚ ℂ)).rootMultiplicity β :=
    (rootMultiplicity_pos (hg.map (algebraMap ℚ ℂ)).ne_zero).mpr
      (by simpa only [IsRoot.def, eval_map, aeval_def] using hgb)
  have hprod : f.map (algebraMap ℚ ℂ) * g.map (algebraMap ℚ ℂ) =
      p.map (algebraMap ℤ ℂ) := by
    rw [← Polynomial.map_mul, hfg, hmap]
  have hmul := rootMultiplicity_mul (x := β)
    (mul_ne_zero (hf.map (algebraMap ℚ ℂ)).ne_zero (hg.map (algebraMap ℚ ℂ)).ne_zero)
  rw [hprod, hsimple] at hmul
  omega

/-- Nonsingularity is sufficient; determinant one is a special case. This is
the exact algebraic bridge from a strict Pisot matrix to irreducibility. -/
theorem irreducible_charpoly_of_isPisotMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (hM : M.IsPisotMatrix) (hdet : M.det ≠ 0) :
    Irreducible ((M.map (Int.cast : ℤ → ℚ)).charpoly) := by
  obtain ⟨θ, hθ⟩ := hM
  have hmapQ : (M.map (Int.cast : ℤ → ℚ)).charpoly =
      M.charpoly.map (algebraMap ℤ ℚ) := by
    simpa using M.charpoly_map (algebraMap ℤ ℚ)
  have hmapR : (M.map (Int.cast : ℤ → ℝ)).charpoly =
      M.charpoly.map (algebraMap ℤ ℝ) := by
    simpa using M.charpoly_map (algebraMap ℤ ℝ)
  have hmapC : (M.map (Int.cast : ℤ → ℂ)).charpoly =
      M.charpoly.map (algebraMap ℤ ℂ) := by
    simpa using M.charpoly_map (algebraMap ℤ ℂ)
  have hc0 : M.charpoly.coeff 0 ≠ 0 := by
    intro h
    apply hdet
    rw [M.det_eq_sign_charpoly_coeff, h, mul_zero]
  have hcast : ((M.map (Int.cast : ℤ → ℝ)).charpoly).map (algebraMap ℝ ℂ) =
      M.charpoly.map (algebraMap ℤ ℂ) := by
    rw [hmapR, Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℝ ℂ]
  have hm := Polynomial.eq_rootMultiplicity_map
    (p := (M.map (Int.cast : ℤ → ℝ)).charpoly)
    (f := algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective θ
  rw [hcast] at hm
  have hs : (M.charpoly.map (algebraMap ℤ ℂ)).rootMultiplicity (θ : ℂ) = 1 :=
    hm.symm.trans hθ.2.1
  rw [hmapQ]
  apply irreducible_map_rat_of_simple_root_and_contracting_roots M.charpoly_monic hc0 hs
  intro z hz hne
  apply hθ.2.2 z ?_ hne
  apply (mem_roots (M.map (Int.cast : ℤ → ℂ)).charpoly_monic.ne_zero).mpr
  rw [hmapC]
  simpa only [IsRoot.def, eval_map, aeval_def] using hz

end

end Papers.periodic_ar_algebraic_transcendence

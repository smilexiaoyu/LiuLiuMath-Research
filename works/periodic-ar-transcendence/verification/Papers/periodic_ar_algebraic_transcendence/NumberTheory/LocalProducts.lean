/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.HeightEstimates
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Replacing one coordinate at one place

The distinguished form may have coefficients in an extension. Ordinary coordinates
are evaluated in the ground field. Factoring the product this way keeps the original
ground field in the eventual linear relation and allows a zero prefix coordinate.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence.FixedBase

public section

open NumberField Height Finset

open Module Real

variable {K F ι : Type*} [Field K] [Field F] [DecidableEq ι]

open Classical in
/-- Identity coordinates except for the specified row at the specified place. -/
@[expose] def forms (w : AbsoluteValue K ℝ) (k : ι) (L : Dual F (ι → F))
    (v : AbsoluteValue K ℝ) (i : ι) : Dual F (ι → F) :=
  if v = w ∧ i = k then L else LinearMap.proj i

theorem forms_independent [Finite ι] (w : AbsoluteValue K ℝ) (k : ι) (L : Dual F (ι → F))
    (hL : L (Pi.single k 1) ≠ 0) (v : AbsoluteValue K ℝ) :
    LinearIndependent F (forms w k L v) := by
  classical
  let := Fintype.ofFinite ι
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  have he (j : ι) : ∑ i, g i * forms w k L v i (Pi.single j 1) = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      using DFunLike.congr_fun hg (Pi.single j 1)
  have hk : g k = 0 := by
    have h := he k
    rw [sum_eq_single k] at h
    · apply (mul_eq_zero.mp h).resolve_right
      by_cases hv : v = w
      · simpa [forms, hv] using hL
      · simp [forms, hv]
    · intro i _ hi
      simp [forms, hi]
    · simp
  intro j
  by_cases hj : j = k
  · exact hj.symm ▸ hk
  have h := he j
  rw [sum_eq_single j] at h
  · simpa [forms, hj] using h
  · intro i _ hi
    by_cases hik : i = k
    · simp [hik, hk]
    · simp [forms, hik, Pi.single_eq_of_ne hi]
  · simp

variable [Fintype ι] [NumberField K] {S : Finset (FinitePlace K)}

/-- The product of all ordinary factors, omitting just the distinguished pair. -/
@[expose] def cofactor (S : Finset (FinitePlace K)) (w : InfinitePlace K) (k : ι)
    (x : ι → K) : ℝ :=
  rest S w (x k) * ∏ i ∈ univ.erase k, mass S (x i)

theorem cofactor_nonneg (S : Finset (FinitePlace K)) (w : InfinitePlace K) (k : ι)
    (x : ι → K) : 0 ≤ cofactor S w k x :=
  mul_nonneg (rest_nonneg _ _ _) (prod_nonneg fun _ _ => mass_nonneg _ _)

theorem finite_ne_infinite (v : FinitePlace K) (w : InfinitePlace K) : v.1 ≠ w.1 := by
  intro h
  have h₂ : v (2 : K) ≤ 1 := by simpa using int_le_one v 2
  rw [FinitePlace.coe_apply] at h₂
  rw [h, ← InfinitePlace.coe_apply] at h₂
  linarith [show w (2 : K) = 2 by simpa using w.map_natCast 2]

omit [DecidableEq ι] in
private theorem volume_prod (S : Finset (FinitePlace K))
    (f : AbsoluteValue K ℝ → ι → ℝ) :
    volume S (fun v => ∏ i, f v i) = ∏ i, volume S (fun v => f v i) := by
  simp only [volume, prod_mul_distrib]
  congr 1
  · simp_rw [← Finset.prod_pow]
    exact Finset.prod_comm
  · exact Finset.prod_comm

omit [DecidableEq ι] in
private theorem volume_div (S : Finset (FinitePlace K))
    (f : AbsoluteValue K ℝ → ι → ℝ) (g : AbsoluteValue K ℝ → ℝ) :
    volume S (fun v => ∏ i, f v i / g v) =
      (∏ i, volume S (fun v => f v i)) / (volume S g) ^ Fintype.card ι := by
  rw [← volume_prod]
  simp only [volume, prod_div_distrib, prod_const, card_univ, div_pow, mul_pow,
    ← mul_div_mul_comm, Finset.prod_pow]
  congr 2
  rw [← Finset.prod_pow]
  refine prod_congr rfl fun v _ => ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul]

theorem volume_congr {f g : AbsoluteValue K ℝ → ℝ} (h : ∀ v ∈ places S, f v = g v) :
    volume S f = volume S g := by
  unfold volume
  congr 1
  · exact prod_congr rfl fun v _ => congrArg (· ^ v.mult) (h v.1 (inf_mem S v))
  · exact prod_congr rfl fun v hv => h v.1 (fin_mem hv)

variable [Algebra K F]

/-- Factoring the normalized approximation product. The degree in the denominator
is precisely the dimension of the vector. -/
theorem factor_volume (w : InfinitePlace K) (k : ι) (L : Dual F (ι → F))
    (e : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (he : ∀ v ∈ places S, ∀ t, e v (algebraMap K F t) = v t) (x : ι → K) :
    volume S (fun v => ∏ i, e v (forms w.1 k L v i (fun j => algebraMap K F (x j))) /
        (⨆ j, v (x j))) =
      ((e w.1 (L (fun j => algebraMap K F (x j)))) ^ w.mult * cofactor S w k x) /
        (volume S (fun v => ⨆ j, v (x j))) ^ Fintype.card ι := by
  classical
  let f (v : AbsoluteValue K ℝ) (i : ι) :=
    e v (forms w.1 k L v i (fun j => algebraMap K F (x j)))
  have hproj (v : AbsoluteValue K ℝ) (hv : v ∈ places S) (i : ι)
      (hi : ¬(v = w.1 ∧ i = k)) : f v i = v (x i) := by
    simp only [f, forms, ite_eq_right hi, LinearMap.proj_apply, he v hv]
  have hrest : volume S (fun v => f v k) =
      (e w.1 (L (fun j => algebraMap K F (x j)))) ^ w.mult * rest S w (x k) := by
    rw [volume, rest, ← mul_prod_erase _ _ (mem_univ w), mul_assoc]
    have hw : f w.1 k = e w.1 (L (fun j => algebraMap K F (x j))) := by simp [f, forms]
    rw [hw]
    congr 1
    congr 1
    · exact prod_congr rfl fun v hv => congrArg (· ^ v.mult)
        (hproj v.1 (inf_mem S v) k fun h => (mem_erase.mp hv).1 (Subtype.ext h.1))
    · exact prod_congr rfl fun v hv => hproj v.1 (fin_mem hv) k
        fun h => finite_ne_infinite v w h.1
  rw [volume_div S f, ← mul_prod_erase _ _ (mem_univ k), hrest, cofactor, mul_assoc]
  congr 3
  unfold mass
  exact prod_congr rfl fun i hi => volume_congr fun v hv =>
    hproj v hv i fun h => (mem_erase.mp hi).1 h.2

omit [DecidableEq ι] in
theorem normalized_bound {x : ι → K} (hx : x ≠ 0) (hint : ∀ i, integralAt S (x i))
    {u ε : ℝ} (hu : 0 ≤ u) (h : u ≤ (mulHeight x) ^ (-ε)) :
    u / (volume S (fun v => ⨆ i, v (x i))) ^ Fintype.card ι ≤
      mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) := by
  refine (div_le_div_of_nonneg_left hu (pow_pos (mulHeight_pos x) _)
    (pow_le_pow_left₀ (mulHeight_pos x).le (height_le_volume hx hint) _)).trans ?_
  rw [show -(Fintype.card ι : ℝ) - ε = -ε - Fintype.card ι by ring,
    Real.rpow_sub (mulHeight_pos x), Real.rpow_natCast]
  exact div_le_div_of_nonneg_right h (pow_nonneg (mulHeight_pos x).le _)

/-- Convert two exponential bounds to the fixed positive exponent in the theorem. -/
theorem exponential_bound {u H A r t : ℝ} (hH : 0 < H) (hA : 0 < A) (hr : 0 < r)
    (h : H ≤ exp (A * t)) (hu : u ≤ exp (-(r * t))) :
    u ≤ H ^ (-(r / A)) := by
  refine hu.trans (le_trans ?_ (Real.rpow_le_rpow_of_nonpos hH h
    (neg_nonpos.mpr (div_pos hr hA).le)))
  rw [← Real.exp_mul]
  apply le_of_eq
  congr 1
  field_simp

end

end Papers.periodic_ar_algebraic_transcendence.FixedBase

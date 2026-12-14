/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Relative products at the places of the fixed base

We index the finite part directly by finite places. The infinite part always uses
multiplicities, with no division by the degree. The product with one place removed
also makes sense for a zero prefix coordinate.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence.FixedBase

public section

open NumberField Height Finset

variable {K ι : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}

/-- The relative product over all infinite places and the indicated finite places. -/
@[expose] def volume (S : Finset (FinitePlace K)) (f : AbsoluteValue K ℝ → ℝ) : ℝ :=
  (∏ v : InfinitePlace K, f v.1 ^ v.mult) * ∏ v ∈ S, f v.1

/-- The contribution of one ordinary coordinate. -/
@[expose] def mass (S : Finset (FinitePlace K)) (x : K) : ℝ := volume S (fun v => v x)

open Classical in
/-- The contribution of the coordinate replaced at the chosen infinite place. -/
@[expose] def rest (S : Finset (FinitePlace K)) (w : InfinitePlace K) (x : K) : ℝ :=
  (∏ v ∈ univ.erase w, v x ^ v.mult) * ∏ v ∈ S, v x

/-- Membership in the ring of integers outside the indicated finite places. -/
@[expose] def integralAt (S : Finset (FinitePlace K)) (x : K) : Prop :=
  ∀ v : FinitePlace K, v ∉ S → v x ≤ 1

/-- The total weight of the finite product. -/
@[expose] def weight (S : Finset (FinitePlace K)) : ℕ := Module.finrank ℚ K + S.card

theorem weight_pos (S : Finset (FinitePlace K)) : 0 < weight S :=
  Nat.add_pos_left Module.finrank_pos _

theorem volume_nonneg (S : Finset (FinitePlace K)) {f : AbsoluteValue K ℝ → ℝ}
    (hf : ∀ v, 0 ≤ f v) : 0 ≤ volume S f :=
  mul_nonneg (prod_nonneg fun _ _ => pow_nonneg (hf _) _) (prod_nonneg fun _ _ => hf _)

theorem mass_nonneg (S : Finset (FinitePlace K)) (x : K) : 0 ≤ mass S x :=
  volume_nonneg S fun v => v.nonneg x

theorem rest_nonneg (S : Finset (FinitePlace K)) (w : InfinitePlace K) (x : K) :
    0 ≤ rest S w x :=
  mul_nonneg (prod_nonneg fun v _ => pow_nonneg (v.1.nonneg _) _)
    (prod_nonneg fun v _ => v.1.nonneg _)

theorem volume_mono {f g : AbsoluteValue K ℝ → ℝ} (hf : ∀ v, 0 ≤ f v)
    (hi : ∀ v : InfinitePlace K, f v.1 ≤ g v.1)
    (hs : ∀ v ∈ S, f v.1 ≤ g v.1) : volume S f ≤ volume S g :=
  mul_le_mul (prod_le_prod₀ (fun _ _ => pow_nonneg (hf _) _) fun v _ =>
    pow_le_pow_left₀ (hf _) (hi v) _) (prod_le_prod₀ (fun _ _ => hf _) hs)
    (prod_nonneg fun _ _ => hf _) (prod_nonneg fun v _ => pow_nonneg ((hf _).trans (hi v)) _)

theorem volume_const (S : Finset (FinitePlace K)) (C : ℝ) :
    volume S (fun _ => C) = C ^ weight S := by
  simp [volume, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, weight, pow_add]

theorem mass_mul (S : Finset (FinitePlace K)) (x y : K) :
    mass S (x * y) = mass S x * mass S y := by
  simp only [mass, volume, map_mul, mul_pow, prod_mul_distrib]
  ring

theorem rest_mul (S : Finset (FinitePlace K)) (w : InfinitePlace K) (x : K) :
    rest S w x * w x ^ w.mult = mass S x := by
  classical
  unfold rest mass volume
  rw [mul_right_comm, prod_erase_mul _ _ (mem_univ w)]
  rfl

theorem mass_eq_one {x : K} (hx : x ≠ 0) (hS : ∀ v : FinitePlace K, v ∉ S → v x = 1) :
    mass S x = 1 := by
  have hs : Function.mulSupport (fun v : FinitePlace K => v x) ⊆ ↑S :=
    fun v hv => by_contra fun h => hv (hS v h)
  have h := prod_abs_eq_one hx
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ hs] at h
  exact h

theorem exists_places {b : K} (hb : b ≠ 0) :
    ∃ S : Finset (FinitePlace K), ∀ v : FinitePlace K, v ∉ S → v b = 1 := by
  classical
  have hf := FinitePlace.hasFiniteMulSupport hb
  refine ⟨hf.toFinset, fun v hv => ?_⟩
  by_contra h
  exact hv (hf.mem_toFinset.mpr h)

theorem integralAt_family [Finite ι] (c : ι → K) :
    ∃ S : Finset (FinitePlace K), ∀ i, integralAt S (c i) := by
  classical
  let bad (i : ι) := Function.mulSupport (fun v : FinitePlace K => max (v (c i)) 1)
  have h : (⋃ i, bad i).Finite :=
    Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport_max_one (c i)
  refine ⟨h.toFinset, fun i v hv => ?_⟩
  by_contra! hlt
  exact hv (h.mem_toFinset.mpr (Set.mem_iUnion.mpr
    ⟨i, ne_of_gt (hlt.trans_le (le_max_left _ _))⟩))

theorem height_le_volume [Finite ι] {x : ι → K} (hx : x ≠ 0) (hS : ∀ i, integralAt S (x i)) :
    mulHeight x ≤ volume S (fun v => ⨆ i, v (x i)) := by
  classical
  rw [NumberField.mulHeight_eq hx, volume]
  refine mul_le_mul_of_nonneg_left ?_
    (prod_nonneg fun v _ => pow_nonneg (Real.iSup_nonneg fun _ => v.1.nonneg _) _)
  let f (v : FinitePlace K) := ⨆ i, v (x i)
  have h : f ≤ (S : Set (FinitePlace K)).mulIndicator f := by
    intro v
    rw [Set.mulIndicator_apply]
    split
    · exact le_rfl
    · exact Real.iSup_le (fun i => hS i v ‹_›) zero_le_one
  exact (finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport_iSup hx)
    (fun v => Real.iSup_nonneg fun _ => v.1.nonneg _)
    (S.finite_toSet.subset Set.mulSupport_mulIndicator_subset) h).trans_eq
      (by rw [← finprod_mem_def, finprod_mem_coe_finset]; rfl)

theorem scalar_volume {x : K} (hS : integralAt S x) :
    mulHeight₁ x = volume S (fun v => max (v x) 1) := by
  rw [NumberField.mulHeight₁_eq, volume]
  refine congrArg (_ * ·) (finprod_eq_finsetProd_of_mulSupport_subset _ ?_)
  exact fun v hv => by_contra fun h => hv (max_eq_right (hS v h))

theorem scalar_bound {x : K} (hS : integralAt S x) {B : ℝ} (hB : 1 ≤ B)
    (hi : ∀ v : InfinitePlace K, v x ≤ B) (hs : ∀ v ∈ S, v x ≤ B) :
    mulHeight₁ x ≤ B ^ weight S := by
  rw [scalar_volume hS, ← volume_const]
  exact volume_mono (fun v => le_trans zero_le_one (le_max_right _ _))
    (fun v => max_le (hi v) hB) fun v hv => max_le (hs v hv) hB

theorem rest_le_height (w : InfinitePlace K) {x : K} (hS : integralAt S x) :
    rest S w x ≤ mulHeight₁ x := by
  classical
  rw [scalar_volume hS, rest, volume]
  refine mul_le_mul ?_ (prod_le_prod₀ (fun v _ => v.1.nonneg _) fun _ _ => le_max_left _ _)
    (prod_nonneg fun v _ => v.1.nonneg _)
    (prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
  exact (prod_le_prod₀ (fun v _ => pow_nonneg (v.1.nonneg _) _)
    fun v _ => pow_le_pow_left₀ (v.1.nonneg _) (le_max_left _ (1 : ℝ)) _).trans
      (prod_le_prod_of_subset_of_one_le₀ (erase_subset _ _)
        (fun _ _ => pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
        fun _ _ _ => one_le_pow₀ (le_max_right _ _))

theorem lower_at_place (w : InfinitePlace K) {x : K} (hx : x ≠ 0) :
    (mulHeight₁ x)⁻¹ ≤ w x ^ w.mult := by
  classical
  obtain ⟨S, hS⟩ := exists_places hx
  have h := rest_le_height w (S := S) (x := x) (fun v hv => (hS v hv).le)
  rw [inv_le_iff_one_le_mul₀ (mulHeight₁_pos x), mul_comm]
  exact (mass_eq_one hx hS).symm.le.trans ((rest_mul S w x).symm.le.trans
    (mul_le_mul_of_nonneg_right h (pow_nonneg (w.1.nonneg _) _)))

theorem int_le_one (v : FinitePlace K) (z : ℤ) : v (z : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v.1) v.1.map_neg (FinitePlace.add_le v)

theorem finite_sum_le_one {I : Finset ι} {f : ι → K} (v : FinitePlace K)
    (h : ∀ i ∈ I, v (f i) ≤ 1) : v (∑ i ∈ I, f i) ≤ 1 := by
  obtain hI | hI := I.eq_empty_or_nonempty
  · simp [hI]
  exact ((show IsNonarchimedean v.1 from v.add_le).apply_sum_le_sup hI).trans
    ((sup'_le_iff _ _).mpr h)

end

end Papers.periodic_ar_algebraic_transcendence.FixedBase

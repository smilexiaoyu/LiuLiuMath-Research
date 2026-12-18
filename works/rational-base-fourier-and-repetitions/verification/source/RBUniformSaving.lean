import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators
namespace RationalBase

def HasUniformSaving (F : Nat → Nat → ℂ) : Prop :=
  ∃ η C : ℝ,0<η ∧ η≤1/2 ∧ 0≤C ∧ ∀ X L : Nat, 0<L →
    ‖F X L‖≤C*(L:ℝ)^(1-η)

namespace HasUniformSaving

theorem of_cut_exponent {F : Nat→Nat→ℂ} {η C : ℝ} (hη : 0<η) (hC : 0≤C)
    (h : ∀ X L : Nat, 0<L → ‖F X L‖≤C*(L:ℝ)^(1-η)) : HasUniformSaving F := by
  refine ⟨min η (1/2),C,lt_min hη (by norm_num),min_le_right _ _,hC,fun X L hL => ?_⟩
  exact (h X L hL).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hL)
      (sub_le_sub_left (min_le_left _ _) _)) hC)

theorem of_bounded {F : Nat→Nat→ℂ} {C : ℝ} (hC : 0≤C)
    (h : ∀ X L : Nat,0<L → ‖F X L‖≤C) : HasUniformSaving F := by
  refine ⟨1/2,C,by norm_num,le_rfl,hC,fun X L hL => ?_⟩
  have h1 : (1:ℝ)≤(L:ℝ)^(1-1/2:ℝ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hL) (by norm_num)
  exact (h X L hL).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hC)

theorem zero : HasUniformSaving (fun _ _ => 0) :=
  of_bounded (C:=0) le_rfl (by simp)

theorem mul_const {F : Nat→Nat→ℂ} (h : HasUniformSaving F) (z : ℂ) :
    HasUniformSaving (fun X L => z*F X L) := by
  obtain ⟨η,C,hη,hη',hC,h⟩ := h
  refine ⟨η,‖z‖*C,hη,hη',mul_nonneg (norm_nonneg _) hC,fun X L hL=>?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h X L hL) (norm_nonneg _)

theorem add {F G : Nat→Nat→ℂ} (hF : HasUniformSaving F) (hG : HasUniformSaving G) :
    HasUniformSaving (fun X L => F X L+G X L) := by
  obtain ⟨η,C,hη,hη',hC,hc⟩ := hF
  obtain ⟨δ,D,hδ,hδ',hD,hd⟩ := hG
  let e := min η δ
  refine ⟨e,C+D,lt_min hη hδ,(min_le_left _ _).trans hη',add_nonneg hC hD,fun X L hL=>?_⟩
  have hL' : (1:ℝ)≤L := Nat.one_le_cast.mpr hL
  have a := (hc X L hL).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL' (sub_le_sub_left (show e≤η from min_le_left _ _) _)) hC)
  have b := (hd X L hL).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL' (sub_le_sub_left (show e≤δ from min_le_right _ _) _)) hD)
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add a b)

theorem sum {I : Type*} (s : Finset I) (F : I → Nat→Nat→ℂ)
    (h : ∀ j∈s,HasUniformSaving (F j)) :
    HasUniformSaving (fun X L => ∑ j∈s,F j X L) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact add (h j (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

#print axioms sum
end HasUniformSaving
end RationalBase

/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

A nontrivial continuous real flow with a surjective self-similarity of
nonintegral scale has no nonzero global period. This supplies the precise
aperiodicity input of physical recognizability, without assuming it.
-/
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.Pisot79.Periods

open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X] (v : Flow ℝ X)

def globalPeriods : AddSubgroup ℝ where
  carrier := {t | ∀ x, v t x = x}
  zero_mem' := fun x => congrFun v.map_zero x
  add_mem' := by
    intro a b ha hb x
    rw [v.map_add, hb, ha]
  neg_mem' := by
    intro a ha x
    have h := v.map_add (-a) a x
    rw [neg_add_cancel, v.map_zero, ha] at h
    exact h.symm

theorem globalPeriods_closed : IsClosed (globalPeriods v : Set ℝ) := by
  have h : (globalPeriods v : Set ℝ) = ⋂ x : X, {t : ℝ | v t x = x} := by
    ext t
    simp [globalPeriods]
  rw [h]
  apply isClosed_iInter
  intro x
  exact isClosed_eq (v.cont'.comp (continuous_id.prodMk continuous_const))
    continuous_const

theorem no_positive_global_period
    (hnontrivial : ∃ t x, v t x ≠ x)
    {β : ℝ} (hβ : ∀ z : ℤ, β ≠ (z : ℝ))
    {f : X → X} (hsurj : Function.Surjective f)
    (hscale : ∀ t x, f (v t x) = v (β * t) (f x)) :
    ∀ p : ℝ, 0 < p → ¬ (∀ x, v p x = x) := by
  have hndense : ¬ Dense (globalPeriods v : Set ℝ) := by
    intro hdense
    obtain ⟨t, x, hx⟩ := hnontrivial
    have ht : t ∈ globalPeriods v := by
      change t ∈ (globalPeriods v : Set ℝ)
      rw [← (globalPeriods_closed v).closure_eq]
      exact hdense t
    exact hx (ht x)
  have hcyclic := (globalPeriods v).dense_or_isCyclic.resolve_left hndense
  obtain ⟨d, hd⟩ :=
    ((globalPeriods v).isAddCyclic_iff_exists_zmultiples_eq).mp hcyclic
  intro p hp hper
  have hdne : d ≠ 0 := by
    intro hd0
    have hm : p ∈ AddSubgroup.zmultiples d := hd.symm ▸ hper
    obtain ⟨z, hz⟩ := hm
    have h0 : p = 0 := by simpa only [hd0, zsmul_zero] using hz.symm
    exact hp.ne' h0
  have hdper : ∀ x, v d x = x := by
    change d ∈ globalPeriods v
    rw [← hd]
    exact AddSubgroup.mem_zmultiples d
  have hscaled : β * d ∈ globalPeriods v := by
    intro x
    obtain ⟨y, rfl⟩ := hsurj x
    rw [← hscale, hdper]
  rw [← hd] at hscaled
  obtain ⟨z, hz⟩ := hscaled
  change z • d = β * d at hz
  rw [zsmul_eq_mul] at hz
  exact hβ z ((mul_right_cancel₀ hdne hz).symm)

#print axioms no_positive_global_period

end LiuLiuMath.Pisot79.Periods

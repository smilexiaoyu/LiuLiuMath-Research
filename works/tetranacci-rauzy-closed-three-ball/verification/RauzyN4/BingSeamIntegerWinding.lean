/-
Portions copyright (c) 2026 DifferentialGeometry contributors.
Released under the Apache License, Version 2.0.
The private covering and lift proofs are adapted from CircleLoopGenerator.lean
and PrimitiveCircleLift.lean in DifferentialGeometry.Topology.
-/
import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Order.IntermediateValue

open Set
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.BingSeamIntegerWinding

private theorem seamCircleCovering :
    IsAddQuotientCoveringMap ((↑) : ℝ → loopCircle) (AddSubgroup.zmultiples (1 : ℝ)) :=
  AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)

private theorem exists_covering_lift (ρ : C(loopCircle, loopCircle)) :
    ∃ (F : C(ℝ, ℝ)) (n : ℤ),
      (∀ t : ℝ, (F t : loopCircle) = ρ (t : loopCircle)) ∧
        ∀ t : ℝ, F (t + 1) = F t + (n : ℝ) := by
  have hcov := seamCircleCovering.isCoveringMap
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (ρ 0)
  obtain ⟨F, ⟨-, hFlift⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    (ρ.comp ⟨fun t : ℝ => (t : loopCircle), AddCircle.continuous_mk' (1 : ℝ)⟩)
    0 c hc
  have hF (t : ℝ) : (F t : loopCircle) = ρ (t : loopCircle) := congrFun hFlift t
  have hz : ((F 1 - F 0 : ℝ) : loopCircle) = 0 := by
    rw [AddCircle.coe_sub, hF, hF, AddCircle.coe_period, AddCircle.coe_zero, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
  have hn' : F 1 = F 0 + (n : ℝ) := by
    have := hn
    simp only [zsmul_eq_mul, mul_one] at this
    linarith
  have hshift : (fun t : ℝ => F (t + 1)) = fun t => F t + (n : ℝ) := by
    refine hcov.eq_of_comp_eq
      (F.continuous.comp (continuous_id.add continuous_const))
      (F.continuous.add continuous_const) ?_ 0 ?_
    · funext t
      change (F (t + 1) : loopCircle) = ((F t + (n : ℝ) : ℝ) : loopCircle)
      rw [hF, AddCircle.coe_add_period, AddCircle.coe_add, hF]
      have hz' : ((n : ℝ) : loopCircle) = 0 := by
        apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
        exact ⟨n, by simp⟩
      rw [hz', add_zero]
    · simpa only [zero_add] using hn'
  exact ⟨F, n, hF, congrFun hshift⟩

/-- Equal endpoints of a real lift give a continuous real value on the circle. -/
theorem descends_of_equal_endpoints (ρ : C(loopCircle, loopCircle)) (F : C(ℝ, ℝ))
    (hlift : ∀ t : ℝ, (F t : loopCircle) = ρ (t : loopCircle))
    (hend : F 0 = F 1) :
    ∃ G : C(loopCircle, ℝ), ∀ z, (G z : loopCircle) = ρ z := by
  refine ⟨⟨AddCircle.liftIco (1 : ℝ) 0 F,
    AddCircle.liftIco_zero_continuous hend F.continuous.continuousOn⟩, ?_⟩
  intro z
  have hz : z ∈ ((↑) : ℝ → loopCircle) '' Ico 0 (0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq]
    exact mem_univ z
  obtain ⟨t, ht, rfl⟩ := hz
  change ((AddCircle.liftIco (1 : ℝ) 0 F (t : loopCircle) : ℝ) : loopCircle) = _
  rw [AddCircle.liftIco_coe_apply ht]
  exact hlift t

/-- The intermediate value theorem on one traversal gives every circle value. -/
theorem surjective_of_nonzero_shift (ρ : C(loopCircle, loopCircle)) (F : C(ℝ, ℝ)) (n : ℤ)
    (hlift : ∀ t : ℝ, (F t : loopCircle) = ρ (t : loopCircle))
    (hshift : ∀ t : ℝ, F (t + 1) = F t + (n : ℝ))
    (hn : n ≠ 0) : Function.Surjective ρ := by
  have hend : F 1 = F 0 + (n : ℝ) := by simpa only [zero_add] using hshift 0
  have covers (b : ℝ) (h : Icc b (b + 1) ⊆ F '' Icc 0 1) : Function.Surjective ρ := by
    intro z
    have hz : z ∈ ((↑) : ℝ → loopCircle) '' Icc b (b + 1) := by
      rw [AddCircle.coe_image_Icc_eq]
      exact mem_univ z
    obtain ⟨u, hu, hzu⟩ := hz
    obtain ⟨t, -, htu⟩ := h hu
    exact ⟨(t : loopCircle), (hlift t).symm.trans ((congrArg ((↑) : ℝ → loopCircle) htu).trans hzu)⟩
  by_cases hpos : 0 < n
  · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    apply covers (F 0)
    intro u hu
    exact intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) F.continuous.continuousOn
      ⟨hu.1, hu.2.trans (by linarith)⟩
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ (-1 : ℤ) by omega)
    apply covers (F 1)
    intro u hu
    exact intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) F.continuous.continuousOn
      ⟨hu.1, hu.2.trans (by linarith)⟩

/-- The integer displacement is independent of the chosen lift for the given circle parameter. -/
theorem integer_shift_unique (ρ : C(loopCircle, loopCircle)) (F G : C(ℝ, ℝ)) (n m : ℤ)
    (hF : ∀ t : ℝ, (F t : loopCircle) = ρ (t : loopCircle))
    (hG : ∀ t : ℝ, (G t : loopCircle) = ρ (t : loopCircle))
    (hsF : ∀ t : ℝ, F (t + 1) = F t + (n : ℝ))
    (hsG : ∀ t : ℝ, G (t + 1) = G t + (m : ℝ)) : n = m := by
  have hz : ((F 0 - G 0 : ℝ) : loopCircle) = 0 := by
    rw [AddCircle.coe_sub, hF, hG, sub_self]
  have hdiff : (fun t : ℝ => F t) = fun t => G t + (F 0 - G 0) := by
    refine seamCircleCovering.isCoveringMap.eq_of_comp_eq
      F.continuous (G.continuous.add continuous_const) ?_ 0 ?_
    · funext t
      change (F t : loopCircle) = ((G t + (F 0 - G 0) : ℝ) : loopCircle)
      rw [AddCircle.coe_add, hz, add_zero, hF, hG]
    · ring
  have h := congrFun hdiff 1
  change F 1 = G 1 + (F 0 - G 0) at h
  have h₁ := hsF 0
  have h₂ := hsG 0
  simp only [zero_add] at h₁ h₂
  exact_mod_cast (show (n : ℝ) = (m : ℝ) by linarith)

theorem exists_nonzero_shift_of_no_real_lift (ρ : C(loopCircle, loopCircle))
    (hno : ¬ ∃ G : C(loopCircle, ℝ), ∀ z, (G z : loopCircle) = ρ z) :
    ∃ (F : C(ℝ, ℝ)) (n : ℤ), n ≠ 0 ∧
      (∀ t : ℝ, (F t : loopCircle) = ρ (t : loopCircle)) ∧
      (∀ t : ℝ, F (t + 1) = F t + (n : ℝ)) ∧ Function.Surjective ρ := by
  obtain ⟨F, n, hlift, hshift⟩ := exists_covering_lift ρ
  have hn : n ≠ 0 := by
    rintro rfl
    exact hno (descends_of_equal_endpoints ρ F hlift (by simpa using (hshift 0).symm))
  exact ⟨F, n, hn, hlift, hshift, surjective_of_nonzero_shift ρ F n hlift hshift hn⟩

end RauzyN4.BingSeamIntegerWinding

import LiuLiuMath.CRC.SuspensionSpace
import Mathlib.Topology.Instances.Int

/-!
# Testing a winding class at the seam

A lift of the loop family has integral values on the base. Uniqueness along
each interval forces its endpoint increment to be the given weight.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension
open unitInterval
variable {X : Type*} [TopologicalSpace X] (T : X → X) (r : Roof X)

lemma real_cont (w : C(X, ℤ)) : Continuous (fun x => (w x : ℝ)) :=
  Int.isClosedEmbedding_coe_real.continuous.comp w.continuous

def wind (w : C(X, ℤ)) : C(Space T r, Circle) :=
  descend T r (fun p => ((p.2.val * (w p.1 : ℝ) : ℝ) : Circle))
    (circle_cont.comp ((continuous_subtype_val.comp continuous_snd).mul
      ((real_cont w).comp continuous_fst))) (by
        intro x
        change ((1 * (w x : ℝ) : ℝ) : Circle) = ((0 * (w (T x) : ℝ) : ℝ) : Circle)
        rw [one_mul, zero_mul, circle_int, AddCircle.coe_zero])

@[simp] theorem wind_arc (w : C(X, ℤ)) (x : X) (t : I) :
    wind T r w (arc T r x t) = ((t.val * (w x : ℝ) : ℝ) : Circle) :=
  descend_arc ..

def winding : C(X, ℤ) →ₗ[ℤ] C(Space T r, Circle) :=
  AddMonoidHom.toIntLinearMap {
    toFun := wind T r
    map_zero' := by
      ext p
      obtain ⟨x,t,rfl⟩ := arc_surjective T r p
      rw [wind_arc, ContinuousMap.zero_apply, Int.cast_zero, mul_zero, AddCircle.coe_zero,
        ContinuousMap.zero_apply]
    map_add' := by
      intro w v
      ext p
      obtain ⟨x,t,rfl⟩ := arc_surjective T r p
      rw [ContinuousMap.add_apply, wind_arc, wind_arc, wind_arc, ContinuousMap.add_apply,
        Int.cast_add, mul_add, AddCircle.coe_add] }

def windClass : C(X, ℤ) →ₗ[ℤ] IntegralH1 (Space T r) :=
  (classMap _).comp (winding T r)

theorem windClass_zero_iff (w : C(X, ℤ)) :
    windClass T r w = 0 ↔ ∃ u : C(X, ℤ), ∀ x, w x = u (T x) - u x := by
  change classMap _ (wind T r w) = 0 ↔ _
  rw [class_zero_iff]
  constructor
  · rintro ⟨U,hU⟩
    have atBase (x : X) : ∃ n : ℤ, (n : ℝ) = U (arc T r x 0) := by
      have h := hU (arc T r x 0)
      rw [wind_arc] at h
      change (U (arc T r x 0) : Circle) = ((0 * (w x : ℝ) : ℝ) : Circle) at h
      rw [zero_mul, AddCircle.coe_zero, AddCircle.coe_eq_zero_iff] at h
      simpa only [zsmul_eq_mul, mul_one] using h
    choose u hu using atBase
    have uc : Continuous u := by
      apply Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
      rw [show (Int.cast : ℤ → ℝ) ∘ u = fun x => U (arc T r x 0) from funext hu]
      exact U.continuous.comp ((continuous_arc T r).comp (continuous_id.prodMk continuous_const))
    refine ⟨⟨u,uc⟩, fun x => ?_⟩
    let d : I → ℝ := fun t => U (arc T r x t) - t.val * (w x : ℝ)
    have dc : Continuous d :=
      (U.continuous.comp ((continuous_arc T r).comp (continuous_const.prodMk continuous_id))).sub
        (continuous_subtype_val.mul continuous_const)
    have dz (t : I) : (d t : Circle) = 0 := by
      unfold d
      rw [AddCircle.coe_sub, hU, wind_arc, sub_self]
    have h := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp dc
      (fun a b => (dz a).trans (dz b).symm) 1 0
    change U (arc T r x 1) - 1 * (w x : ℝ) = U (arc T r x 0) - 0 * (w x : ℝ) at h
    rw [one_mul, zero_mul, sub_zero, seam, ← hu, ← hu] at h
    change w x = u (T x) - u x
    have hh : (w x : ℝ) = (u (T x) : ℝ) - (u x : ℝ) := by
      rw [← h, sub_sub_cancel]
    exact_mod_cast hh
  · rintro ⟨u,hu⟩
    let F : X × I → ℝ := fun p => (u p.1 : ℝ) + p.2.val * (w p.1 : ℝ)
    have hc : Continuous F := ((real_cont u).comp continuous_fst).add
      ((continuous_subtype_val.comp continuous_snd).mul ((real_cont w).comp continuous_fst))
    have hs (x : X) : F (x,1) = F (T x,0) := by
      change (u x : ℝ) + 1 * (w x : ℝ) = (u (T x) : ℝ) + 0 * (w (T x) : ℝ)
      rw [one_mul, zero_mul, add_zero, hu x, Int.cast_sub, add_sub_cancel]
    refine ⟨descend T r F hc hs, fun p => ?_⟩
    obtain ⟨x,t,rfl⟩ := arc_surjective T r p
    rw [descend_arc, wind_arc]
    unfold F
    rw [AddCircle.coe_add, circle_int, zero_add]

end LiuLiuMath.CRC.Suspension

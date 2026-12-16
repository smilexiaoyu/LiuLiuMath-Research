import RauzyN4.BingEssentialStageLabels
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Separation.DisjointCover

/-! A homotopy right inverse of a sphere label forces coincidence with
every continuous test map into any contractible closed parameter patch. -/
noncomputable section
open Set Metric Topology DifferentialGeometry.Topology
namespace RauzyN4.BingDiskCoincidence
open BingSphereLabelBarrier (E S2)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

def Universal {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) : Prop :=
  ∀ g : C(X,Y), ∃ x, f x = g x

theorem Universal.surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X,Y)} (hf : Universal f) : Function.Surjective f :=
  fun y => hf (ContinuousMap.const _ y)

private def antipode : C(S2,S2) :=
  ⟨fun x => -x, (continuous_subtype_val.neg).subtype_mk _⟩

private theorem homotopic_antipode_of_ne {X : Type*} [TopologicalSpace X]
    (r u : C(X,S2)) (hne : ∀ x, r x ≠ u x) : r.Homotopic (antipode.comp u) := by
  let V : C(unitInterval × X,E) := {
    toFun z := (1-(z.1 : ℝ)) • (r z.2 : E) - (z.1 : ℝ) • (u z.2 : E)
    continuous_toFun := by fun_prop }
  have hV (z : unitInterval × X) : V z ≠ 0 := by
    intro hz
    have he : (1-(z.1 : ℝ)) • (r z.2 : E) = (z.1 : ℝ) • (u z.2 : E) := sub_eq_zero.mp hz
    have hn := congrArg norm he
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr z.1.property.2),
      mem_sphere_zero_iff_norm.mp (r z.2).property,mul_one,norm_smul,
      Real.norm_of_nonneg z.1.property.1,mem_sphere_zero_iff_norm.mp (u z.2).property,mul_one] at hn
    have ht : (z.1 : ℝ) ≠ 0 := by linarith
    rw [hn] at he
    have hs := congrArg (fun a : E => (z.1 : ℝ)⁻¹ • a) he
    simp only [smul_smul,inv_mul_cancel₀ ht,one_smul] at hs
    exact hne _ (Subtype.ext hs)
  refine ⟨{ toFun := fun z => ⟨NormedSpace.normalize (V z),
              mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hV z))⟩
            continuous_toFun := (((continuous_norm.comp V.continuous).inv₀
              fun z => norm_ne_zero_iff.mpr (hV z)).smul V.continuous).subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    simp [V,NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (r x).property)]
  · intro x
    apply Subtype.ext
    change NormedSpace.normalize (V (1,x)) = -(u x : E)
    simp [V,NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp (u x).property)]

theorem meets_contractible_test {X : Type*} [TopologicalSpace X]
    (r : C(X,S2)) (v : C(S2,X)) (h : (ContinuousMap.id S2).Homotopic (r.comp v))
    (D : Set S2) [ContractibleSpace D] (w : C(X,D)) : ∃ x, r x = (w x : S2) := by
  by_contra! hn
  let inc : C(D,S2) := ⟨Subtype.val,continuous_subtype_val⟩
  let u := inc.comp w
  have ha := homotopic_antipode_of_ne r u hn
  have he := h.trans (ha.comp (ContinuousMap.Homotopic.refl v))
  have hnull : ((antipode.comp u).comp v).Nullhomotopic := by
    exact (((id_nullhomotopic D).comp_right (antipode.comp inc)).comp_left w).comp_left v
  obtain ⟨y,hy⟩ := hnull
  have bad : (ContinuousMap.id S2).Nullhomotopic := ⟨y,he.trans hy⟩
  obtain ⟨k,hk⟩ := exists_continuous_closedBall_of_nullhomotopic bad
  exact FixedPoint.not_exists_retraction_closedBall_sphere (E := E) (by simp)
    ⟨k,k.continuous,fun x => DFunLike.congr_fun hk x⟩

def toPatch {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (D : Set Y) : C(↥(f ⁻¹' D),D) :=
  ⟨fun x => ⟨f x,x.property⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem universal_patch_of_sphere {X : Type} [TopologicalSpace X] [NormalSpace X]
    (r : C(X,S2)) (v : C(S2,X)) (h : (ContinuousMap.id S2).Homotopic (r.comp v))
    (D : Set S2) (hD : IsClosed D) [ContractibleSpace D] [TietzeExtension.{0,0} D] :
    Universal (toPatch r D) := by
  intro w
  obtain ⟨u,hu⟩ := w.exists_restrict_eq (hD.preimage r.continuous)
  obtain ⟨x,hx⟩ := meets_contractible_test r v h D u
  have hxin : r x ∈ D := hx ▸ (u x).property
  refine ⟨⟨x,hxin⟩,?_⟩
  exact (Subtype.ext hx).trans (DFunLike.congr_fun hu ⟨x,hxin⟩)

theorem Universal.toPatch {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormalSpace X]
    {f : C(X,Y)} (hf : Universal f) (D : Set Y) (hD : IsClosed D) [TietzeExtension.{0,0} D] :
    Universal (toPatch f D) := by
  intro w
  obtain ⟨u,hu⟩ := w.exists_restrict_eq (hD.preimage f.continuous)
  obtain ⟨x,hx⟩ := hf ((⟨Subtype.val,continuous_subtype_val⟩ : C(D,Y)).comp u)
  have he : f x = (u x : Y) := hx
  have hxin : f x ∈ D := he ▸ (u x).property
  refine ⟨⟨x,hxin⟩,?_⟩
  exact (Subtype.ext he).trans (DFunLike.congr_fun hu ⟨x,hxin⟩)
end RauzyN4.BingDiskCoincidence

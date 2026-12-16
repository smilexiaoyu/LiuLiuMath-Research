import Mathlib.Analysis.Normed.Module.Convex
import RauzyN4.CanonicalRimRadial
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.CanonicalRim
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

def innerBallHomeomorph : RawInner ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun z := ⟨z.val.val,by simpa only [Metric.mem_ball,dist_zero_right] using z.property⟩
  invFun z := ⟨⟨z.val,Metric.ball_subset_closedBall z.property⟩,by
    simpa only [Metric.mem_ball,dist_zero_right] using z.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def diskOfCircle (z : Circle) : Disk := ⟨z.val,by
  simp only [Metric.mem_closedBall,dist_zero_right,Circle.norm_coe,le_refl]⟩
theorem continuous_diskOfCircle : Continuous diskOfCircle := continuous_subtype_val.subtype_mk _

variable (R : Disk → Disk → Prop) (hR : BoundaryOnly R)

def actualInnerBallHomeomorph : ↥(inner R hR) ≃ₜ Metric.ball (0 : ℂ) 1 :=
  (innerHomeomorph R hR).symm.trans innerBallHomeomorph
theorem inner_contractible : ContractibleSpace ↥(inner R hR) := by
  letI : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0,by simp⟩
  exact (actualInnerBallHomeomorph R hR).contractibleSpace

def rimCircleMap : C(Circle,↥(rim R hR)) :=
  ⟨fun z => ⟨mk R (diskOfCircle z),z.norm_coe⟩,
    ((mk R).continuous.comp continuous_diskOfCircle).subtype_mk _⟩
theorem rimCircleMap_surjective : Function.Surjective (rimCircleMap R hR) := by
  intro x
  obtain ⟨z,hz⟩ := Quot.exists_rep x.val
  have hn : ‖(z : ℂ)‖ = 1 := by
    change radius R hR (Quot.mk R z) = 1
    rw [hz]; exact x.property
  let c : Circle := ⟨z.val,mem_sphere_zero_iff_norm.mpr hn⟩
  refine ⟨c,Subtype.ext ?_⟩
  exact hz
theorem rim_pathConnected : PathConnectedSpace ↥(rim R hR) :=
  (rimCircleMap_surjective R hR).pathConnectedSpace (rimCircleMap R hR).continuous

theorem rim_radius_pos (x : ↥(rim R hR)) : 0 < radius R hR x.val :=
  lt_of_lt_of_eq zero_lt_one x.property.symm

def rimOuterHomeomorph : ↥(rimInOuter R hR) ≃ₜ ↥(rim R hR) where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,rim_radius_pos R hR x⟩,x.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def rimInclusion : C(↥(rim R hR),↥(outer R hR)) :=
  ⟨fun x => ⟨x.val,rim_radius_pos R hR x⟩,
    continuous_subtype_val.subtype_mk _⟩
def rimRetraction : C(↥(outer R hR),↥(rim R hR)) :=
  (rimOuterHomeomorph R hR : C(_, _)).comp (rimStrongRetract R hR).retraction

def outerRimHomotopyEquiv : ↥(outer R hR) ≃ₕ ↥(rim R hR) :=
  (rimStrongRetract R hR).toHomotopyEquiv.trans (rimOuterHomeomorph R hR).toHomotopyEquiv

@[simp] theorem rimRetraction_inclusion (x : ↥(rim R hR)) :
    rimRetraction R hR (rimInclusion R hR x) = x := by
  apply Subtype.ext
  change (pushed R hR 1 (rimInclusion R hR x)).val = x.val
  exact congrArg (fun y : ↥(outer R hR) => y.val)
    (pushed_fixed R hR 1 (rimInclusion R hR x) x.property)

/-- The homotopy equivalence's inverse is the original inclusion. -/
theorem outerRim_inverse_is_inclusion :
    (outerRimHomotopyEquiv R hR).invFun = rimInclusion R hR := rfl
theorem outerRim_forward_is_retraction :
    (outerRimHomotopyEquiv R hR).toFun = rimRetraction R hR := rfl

def pushPath (x : ↥(outer R hR)) : Path x (rimInclusion R hR (rimRetraction R hR x)) :=
  (rimStrongRetract R hR).homotopy.toHomotopy.evalAt x

theorem outer_pathConnected : PathConnectedSpace ↥(outer R hR) := by
  letI := rim_pathConnected R hR
  exact {
    nonempty := ⟨rimInclusion R hR (rimCircleMap R hR 1)⟩
    joined x y := ⟨((pushPath R hR x).trans
      ((PathConnectedSpace.somePath (rimRetraction R hR x) (rimRetraction R hR y)).map
        (rimInclusion R hR).continuous)).trans (pushPath R hR y).symm⟩ }

theorem outer_inner_cover : outer R hR ∪ inner R hR = univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases h : radius R hR x < 1
  · exact Or.inr h
  · exact Or.inl (lt_of_lt_of_le zero_lt_one (le_of_not_gt h))

def overlap : Set (Space R) := outer R hR ∩ inner R hR
abbrev RawOverlap := {z : Disk // 0 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1}
def rawOverlapMap : C(RawOverlap,↥(overlap R hR)) :=
  ⟨fun z => ⟨mk R z.val,z.property⟩,
    ((mk R).continuous.comp continuous_subtype_val).subtype_mk _⟩
theorem rawOverlap_quotient : IsQuotientMap (rawOverlapMap R hR) :=
  isQuotientMap_quot_mk.restrictPreimage_isOpen ((outer_open R hR).inter (inner_open R hR))
theorem rawOverlap_injective : Function.Injective (rawOverlapMap R hR) := by
  intro x y h
  exact Subtype.ext ((mk_eq_iff_of_lt R hR x.property.2).mp (congrArg Subtype.val h))
def overlapHomeomorph : RawOverlap ≃ₜ ↥(overlap R hR) :=
  (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨rawOverlap_quotient R hR,rawOverlap_injective R hR⟩).homeomorph (rawOverlapMap R hR)

end RauzyN4.CanonicalRim

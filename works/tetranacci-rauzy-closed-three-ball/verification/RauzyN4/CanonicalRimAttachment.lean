import RauzyN4.CanonicalRimOverlap
import RauzyN4.CanonicalRimVanKampen
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
open RauzyN4.RimVanKampen
namespace RauzyN4.CanonicalRim
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Basepoint equality and composition are retained in every map comparison. -/
theorem piMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (x : X) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  ext p
  induction p using Path.Homotopic.Quotient.ind with
  | mk q => rfl

theorem piMap_triangle {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (h : C(X,Z))
    (he : g.comp f = h) (x : X) :
    (FundamentalGroup.mapOfEq g (congrArg (fun k : C(X,Z) => k x) he)).comp
      (FundamentalGroup.map f x) = FundamentalGroup.map h x := by
  subst h
  ext p
  change FundamentalGroup.mapOfEq g rfl (FundamentalGroup.map f x p) = _
  rw [FundamentalGroup.mapOfEq_apply]
  induction p using Path.Homotopic.Quotient.ind with
  | mk q => rfl

def circleGenerator : FundamentalGroup Circle (1:Circle) :=
  fundamentalGroupCircleEquivInt.symm (Multiplicative.ofAdd (1:ℤ))
theorem circle_generated (a : FundamentalGroup Circle (1:Circle)) :
    a ∈ Subgroup.zpowers circleGenerator := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨Multiplicative.toAdd (fundamentalGroupCircleEquivInt a),?_⟩
  apply fundamentalGroupCircleEquivInt.injective
  simp only [circleGenerator,map_zpow,MulEquiv.apply_symm_apply]
  change Multiplicative.ofAdd ((Multiplicative.toAdd (fundamentalGroupCircleEquivInt a)) • (1:ℤ)) = _
  simp

variable (R : Disk → Disk → Prop) (hR : BoundaryOnly R)
def overlapBase : ↥(overlap R hR) := overlapCircleMap R hR 1
def outerBase : ↥(outer R hR) := overlapToOuter R hR (overlapBase R hR)
def rimBase : ↥(rim R hR) := rimCircleMap R hR 1
def outerInclusion : C(↥(outer R hR),Space R) := ⟨Subtype.val,continuous_subtype_val⟩

def circleOverlapGroupEquiv : FundamentalGroup Circle (1:Circle) ≃*
    FundamentalGroup ↥(overlap R hR) (overlapBase R hR) :=
  fundamentalGroupMulEquivOfHomotopyEquiv (overlapCircleEquiv R hR).symm
    1 (overlapBase R hR) rfl
theorem circleOverlapGroupEquiv_map :
    (circleOverlapGroupEquiv R hR).toMonoidHom = FundamentalGroup.map (overlapCircleMap R hR) 1 := by
  ext p
  change FundamentalGroup.mapOfEq (overlapCircleMap R hR) rfl p = _
  rw [FundamentalGroup.mapOfEq_apply]
  induction p using Path.Homotopic.Quotient.ind with
  | mk q => rfl

def overlapGenerator : FundamentalGroup ↥(overlap R hR) (overlapBase R hR) :=
  circleOverlapGroupEquiv R hR circleGenerator
theorem overlap_generated (a : FundamentalGroup ↥(overlap R hR) (overlapBase R hR)) :
    a ∈ Subgroup.zpowers (overlapGenerator R hR) := by
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (circle_generated ((circleOverlapGroupEquiv R hR).symm a))
  refine Subgroup.mem_zpowers_iff.mpr ⟨k,?_⟩
  have h := congrArg (circleOverlapGroupEquiv R hR) hk
  simpa only [overlapGenerator,map_zpow,MulEquiv.apply_symm_apply] using h

def outerRimGroupEquiv : FundamentalGroup ↥(outer R hR) (outerBase R hR) ≃*
    FundamentalGroup ↥(rim R hR) (rimBase R hR) :=
  fundamentalGroupMulEquivOfHomotopyEquiv (outerRimHomotopyEquiv R hR)
    (outerBase R hR) (rimBase R hR) (retraction_overlap_circle R hR 1)
def outerMeridian : FundamentalGroup ↥(outer R hR) (outerBase R hR) :=
  FundamentalGroup.map (overlapToOuter R hR) (overlapBase R hR) (overlapGenerator R hR)
def rimMeridian : FundamentalGroup ↥(rim R hR) (rimBase R hR) :=
  FundamentalGroup.map (rimCircleMap R hR) 1 circleGenerator

/-- The only attaching relation transports to the actual entire boundary map,
not to an arbitrary unnamed normal generator. -/
theorem meridian_transport : outerRimGroupEquiv R hR (outerMeridian R hR) = rimMeridian R hR := by
  have he : (outerRimGroupEquiv R hR).toMonoidHom.comp
      ((FundamentalGroup.map (overlapToOuter R hR) (overlapBase R hR)).comp
        (circleOverlapGroupEquiv R hR).toMonoidHom) =
      FundamentalGroup.map (rimCircleMap R hR) 1 := by
    rw [circleOverlapGroupEquiv_map]
    have hc := piMap_comp (overlapCircleMap R hR) (overlapToOuter R hR) (1:Circle)
    have hec := congrArg
      (fun f : FundamentalGroup Circle (1:Circle) →*
        FundamentalGroup ↥(outer R hR) (outerBase R hR) =>
        (outerRimGroupEquiv R hR).toMonoidHom.comp f) hc
    exact hec.trans (piMap_triangle
      ((overlapToOuter R hR).comp (overlapCircleMap R hR))
      (rimRetraction R hR) (rimCircleMap R hR) (retraction_overlap_circle_map R hR) 1)
  exact congrArg (fun f => f circleGenerator) he

def outerGroupMap : FundamentalGroup ↥(outer R hR) (outerBase R hR) →*
    FundamentalGroup (Space R) (overlapBase R hR).val :=
  FundamentalGroup.map (outerInclusion R hR) (outerBase R hR)

theorem outerGroupMap_is_vanKampen :
    (VanKampen.fundamentalGroupLeftToAmbient (outer R hR)
      (overlapBase R hR).val (overlapBase R hR).property.1).hom = outerGroupMap R hR := by
  ext g
  change FundamentalGroup.mapOfEq (outerInclusion R hR) rfl g =
    FundamentalGroup.map (outerInclusion R hR) (outerBase R hR) g
  rw [FundamentalGroup.mapOfEq_apply]
  induction g using Path.Homotopic.Quotient.ind with
  | mk q => rfl

theorem overlapMap_is_vanKampen :
    (VanKampen.fundamentalGroupInterToLeft (outer R hR) (inner R hR)
      (overlapBase R hR).val (overlapBase R hR).property).hom =
      FundamentalGroup.map (overlapToOuter R hR) (overlapBase R hR) := by
  ext g
  change FundamentalGroup.mapOfEq (overlapToOuter R hR) rfl g =
    FundamentalGroup.map (overlapToOuter R hR) (overlapBase R hR) g
  rw [FundamentalGroup.mapOfEq_apply]
  induction g using Path.Homotopic.Quotient.ind with
  | mk q => rfl

theorem outerGroupMap_surjective : Function.Surjective (outerGroupMap R hR) := by
  letI := outer_pathConnected R hR
  letI := inner_contractible R hR
  letI : SimplyConnectedSpace ↥(inner R hR) := SimplyConnectedSpace.ofContractible _
  letI : PathConnectedSpace ↥(outer R hR ∩ inner R hR) :=
    pathConnectedSpace_of_homotopyEquiv (overlapCircleEquiv R hR).symm
  have hh := RimVanKampen.surjective_fundamentalGroupLeftToAmbient
    (outer R hR) (inner R hR) (outer_open R hR) (inner_open R hR)
    (outer_inner_cover R hR) (overlapBase R hR).val (overlapBase R hR).property
  rwa [outerGroupMap_is_vanKampen] at hh

theorem outerGroupMap_kernel : (outerGroupMap R hR).ker =
    Subgroup.normalClosure {outerMeridian R hR} := by
  letI := outer_pathConnected R hR
  letI := inner_contractible R hR
  letI : SimplyConnectedSpace ↥(inner R hR) := SimplyConnectedSpace.ofContractible _
  letI : PathConnectedSpace ↥(outer R hR ∩ inner R hR) :=
    pathConnectedSpace_of_homotopyEquiv (overlapCircleEquiv R hR).symm
  have hh := RimVanKampen.ker_fundamentalGroupLeftToAmbient_eq_normalClosure_singleton
    (outer R hR) (inner R hR) (outer_open R hR) (inner_open R hR)
    (outer_inner_cover R hR) (overlapBase R hR).val (overlapBase R hR).property
    (overlapGenerator R hR) (overlap_generated R hR)
  rw [outerGroupMap_is_vanKampen,overlapMap_is_vanKampen] at hh
  exact hh

theorem ker_precomp_equiv {G H K : Type*} [Group G] [Group H] [Group K]
    (f : G →* H) (e : G ≃* K) :
    (f.comp e.symm.toMonoidHom).ker = f.ker.map e.toMonoidHom := by
  ext x
  constructor
  · intro hx
    exact Subgroup.mem_map.mpr ⟨e.symm x,hx,e.apply_symm_apply x⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hx
    change f (e.symm (e y)) = 1
    simpa using hy

def rimAttachmentAtHalf : FundamentalGroup ↥(rim R hR) (rimBase R hR) →*
    FundamentalGroup (Space R) (overlapBase R hR).val :=
  (outerGroupMap R hR).comp (outerRimGroupEquiv R hR).symm.toMonoidHom

theorem rimAttachmentAtHalf_surjective : Function.Surjective (rimAttachmentAtHalf R hR) :=
  (outerGroupMap_surjective R hR).comp (outerRimGroupEquiv R hR).symm.surjective
theorem rimAttachmentAtHalf_kernel : (rimAttachmentAtHalf R hR).ker =
    Subgroup.normalClosure {rimMeridian R hR} := by
  rw [rimAttachmentAtHalf,ker_precomp_equiv,outerGroupMap_kernel,
    Subgroup.map_normalClosure {outerMeridian R hR} (outerRimGroupEquiv R hR).toMonoidHom (outerRimGroupEquiv R hR).surjective,Set.image_singleton]
  change Subgroup.normalClosure {outerRimGroupEquiv R hR (outerMeridian R hR)} = _
  rw [meridian_transport]

def centerRay (t : unitInterval) : Disk := ⟨((t:ℝ)/2) • (1:ℂ),by
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,norm_one,mul_one,
    abs_of_nonneg (div_nonneg t.property.1 (by norm_num))]
  linarith [t.property.2]⟩
def centerToHalf : Path (center R) (overlapBase R hR).val where
  toFun t := mk R (centerRay t)
  continuous_toFun := (mk R).continuous.comp
    (((continuous_subtype_val.div_const 2).smul continuous_const).subtype_mk _)
  source' := by apply congrArg (mk R); apply Subtype.ext; simp [centerRay]
  target' := by apply congrArg (mk R); apply Subtype.ext; simp [centerRay,overlapBase,overlapCircleMap,halfCircle,halfDisk]

def originalAttachment : FundamentalGroup ↥(rim R hR) (rimBase R hR) →*
    FundamentalGroup (Space R) (center R) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (centerToHalf R hR).symm).toMonoidHom.comp
    (rimAttachmentAtHalf R hR)

theorem originalAttachment_surjective : Function.Surjective (originalAttachment R hR) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (centerToHalf R hR).symm).surjective.comp
    (rimAttachmentAtHalf_surjective R hR)
theorem originalAttachment_kernel : (originalAttachment R hR).ker =
    Subgroup.normalClosure {rimMeridian R hR} := by
  have he : (originalAttachment R hR).ker = (rimAttachmentAtHalf R hR).ker := by
    ext x
    let E := FundamentalGroup.fundamentalGroupMulEquivOfPath (centerToHalf R hR).symm
    change E (rimAttachmentAtHalf R hR x) = 1 ↔ rimAttachmentAtHalf R hR x = 1
    constructor
    · intro h; exact E.injective (h.trans E.map_one.symm)
    · intro h; rw [h,E.map_one]
  exact he.trans (rimAttachmentAtHalf_kernel R hR)

/-- Exact single-relation quotient of the actual boundary group, at the
ORIGINAL disk-center basepoint, with a pointwise evaluation equation. -/
theorem original_quotient_equivalence :
    ∃ E : (FundamentalGroup ↥(rim R hR) (rimBase R hR) ⧸
      Subgroup.normalClosure {rimMeridian R hR}) ≃* FundamentalGroup (Space R) (center R),
      ∀ g, E (QuotientGroup.mk g) = originalAttachment R hR g := by
  let Q := QuotientGroup.quotientMulEquivOfEq (originalAttachment_kernel R hR).symm
  let E := QuotientGroup.quotientKerEquivOfSurjective (originalAttachment R hR)
    (originalAttachment_surjective R hR)
  exact ⟨Q.trans E,fun _ => rfl⟩

end RauzyN4.CanonicalRim

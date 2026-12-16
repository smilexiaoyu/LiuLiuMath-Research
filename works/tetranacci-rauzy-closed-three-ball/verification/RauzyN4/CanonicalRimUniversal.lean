import RauzyN4.CanonicalRimAttachment

/-! The actual rim is a quotient of the actual circle, and filling the disk
 imposes exactly the original meridian on every group representation. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.CanonicalRim
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def rawOuterDirection : C(RawOuter,Circle) :=
  ⟨fun z => ⟨((rawPush 1 z).val : ℂ),mem_sphere_zero_iff_norm.mpr (rawPush_one_norm z)⟩,
    (continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_rawPush.comp (continuous_const.prodMk continuous_id)))).subtype_mk _⟩

variable (R : Disk → Disk → Prop) (hR : BoundaryOnly R)

theorem rimRetraction_quotient : IsQuotientMap (rimRetraction R hR) :=
  IsQuotientMap.of_inverse (rimInclusion R hR).continuous (rimRetraction R hR).continuous
    (rimRetraction_inclusion R hR)

theorem raw_rim_triangle :
    (rimCircleMap R hR).comp rawOuterDirection =
      (rimRetraction R hR).comp (rawOuterMap R hR) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change mk R (diskOfCircle (rawOuterDirection z)) =
    (pushed R hR 1 (rawOuterMap R hR z)).val
  rw [pushed_mk]
  rfl

theorem rimCircleMap_quotient : IsQuotientMap (rimCircleMap R hR) := by
  apply IsQuotientMap.of_comp rawOuterDirection.continuous (rimCircleMap R hR).continuous
  have h := (rimRetraction_quotient R hR).comp (rawOuter_quotient R hR)
  change IsQuotientMap ((rimCircleMap R hR).comp rawOuterDirection : RawOuter → ↥(rim R hR))
  rw [raw_rim_triangle]
  exact h

/-- The relation is equality of the original quotient images, not an invented
finite-graph incidence relation. Its exact EqvGen interpretation is proved below. -/
def boundaryQuotientHomeomorph :
    Quotient (Setoid.ker (rimCircleMap R hR)) ≃ₜ ↥(rim R hR) :=
  (rimCircleMap_quotient R hR).homeomorph

theorem boundaryQuotient_original_point (z : Circle) :
    boundaryQuotientHomeomorph R hR (@Quotient.mk' Circle (Setoid.ker (rimCircleMap R hR)) z) = rimCircleMap R hR z := rfl

theorem boundary_identification_exact (z w : Circle) :
    rimCircleMap R hR z = rimCircleMap R hR w ↔
      Relation.EqvGen R (diskOfCircle z) (diskOfCircle w) := by
  constructor
  · intro h
    exact Quot.eqvGen_exact (congrArg (fun x : ↥(rim R hR) => x.val) h)
  · intro h
    exact Subtype.ext (Quot.eqvGen_sound h)

/-- Every representation factors uniquely precisely when it kills the actual
attaching meridian. Source and target retain their original geometric basepoints. -/
theorem representation_factors_iff (G : Type*) [Group G]
    (rho : FundamentalGroup ↥(rim R hR) (rimBase R hR) →* G) :
    (∃! phi : FundamentalGroup (Space R) (center R) →* G,
      phi.comp (originalAttachment R hR) = rho) ↔ rho (rimMeridian R hR) = 1 := by
  constructor
  · rintro ⟨phi,hphi,_⟩
    have hm : rimMeridian R hR ∈ (originalAttachment R hR).ker := by
      rw [originalAttachment_kernel]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    have h := congrArg (fun f => f (rimMeridian R hR)) hphi
    change phi (originalAttachment R hR (rimMeridian R hR)) = rho (rimMeridian R hR) at h
    change originalAttachment R hR (rimMeridian R hR) = 1 at hm
    rw [hm,map_one] at h
    exact h.symm
  · intro hrho
    obtain ⟨E,hE⟩ := original_quotient_equivalence R hR
    have hN : Subgroup.normalClosure {rimMeridian R hR} ≤ rho.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro x rfl
      exact hrho
    let L := QuotientGroup.lift (Subgroup.normalClosure {rimMeridian R hR}) rho hN
    let phi := L.comp E.symm.toMonoidHom
    have hphi : phi.comp (originalAttachment R hR) = rho := by
      ext g
      change L (E.symm (originalAttachment R hR g)) = rho g
      rw [← hE g,E.symm_apply_apply]
      rfl
    refine ⟨phi,hphi,?_⟩
    intro psi hpsi
    apply MonoidHom.ext
    intro y
    obtain ⟨g,rfl⟩ := originalAttachment_surjective R hR y
    exact (congrArg (fun f => f g) hpsi).trans (congrArg (fun f => f g) hphi).symm

end RauzyN4.CanonicalRim

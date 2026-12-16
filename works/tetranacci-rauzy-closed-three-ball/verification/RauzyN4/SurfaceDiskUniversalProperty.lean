import RauzyN4.ActualSurfaceDiskRelation

/-! Exact universal property, retaining the original inclusion and the actual
boundary word. No new normal-generation premise is requested. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.SurfaceDiskUniversalProperty
open SurfaceDiskGoal ActualSurfaceDiskGeometry SurfaceDiskRelationGoal ActualSurfaceDiskRelation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace SurfaceDiskGoal.Plane S] [PathConnectedSpace S]
  (d : ChartDisk S) (a : ↥(core d)) (q : Path a (boundaryLoop d 0))

/-- Arbitrary target groups and arbitrary representations, not only abelian ones. -/
theorem descends_iff_kills_actual_boundary {G : Type*} [Group G]
    (rho : FundamentalGroup ↥(core d) a →* G) :
    (∃! phi : FundamentalGroup S a.val →* G,
      phi.comp (FundamentalGroup.map (coreInclusion d) a) = rho) ↔
      rho (meridian d a q) = 1 := by
  let f : FundamentalGroup ↥(core d) a →* FundamentalGroup S a.val :=
    FundamentalGroup.map (coreInclusion d) a
  have hf := actual_pi1_surjective d a
  have hk := actual_kernel_exact d a q
  constructor
  · rintro ⟨phi,hphi,_⟩
    have hm : f (meridian d a q) = 1 := by
      change meridian d a q ∈ f.ker
      rw [hk]
      exact Subgroup.subset_normalClosure (mem_singleton _)
    have hv := DFunLike.congr_fun hphi (meridian d a q)
    change phi (f (meridian d a q)) = _ at hv
    rw [hm] at hv
    exact hv.symm.trans (map_one phi)
  · intro hkill
    have hker : f.ker ≤ rho.ker := by
      rw [hk]
      apply Subgroup.normalClosure_le_normal
      rintro x rfl
      exact hkill
    let phi := f.liftOfSurjective hf ⟨rho,hker⟩
    have hp (g : FundamentalGroup ↥(core d) a) : phi (f g) = rho g :=
      f.liftOfRightInverse_comp_apply (Function.surjInv hf)
        (Function.rightInverse_surjInv hf) ⟨rho,hker⟩ g
    refine ⟨phi,MonoidHom.ext hp,?_⟩
    intro psi hpsi
    apply MonoidHom.ext
    intro y
    obtain ⟨g,rfl⟩ := hf y
    exact (DFunLike.congr_fun hpsi g).trans (hp g).symm

/-- Changing an actual connector changes no relation subgroup. -/
theorem connector_independent_relation (q' : Path a (boundaryLoop d 0)) :
    Subgroup.normalClosure {meridian d a q} = Subgroup.normalClosure {meridian d a q'} :=
  (actual_kernel_exact d a q).symm.trans (actual_kernel_exact d a q')

/-- If a future geometric spine provides a free basis, the exact relation
is the IMAGE of the produced boundary loop, not a guessed standard word. -/
theorem presentation_from_actual_free_basis {A : Type*}
    (B : FundamentalGroup ↥(core d) a ≃* FreeGroup A) :
    ∃ E : PresentedGroup ({B (meridian d a q)} : Set (FreeGroup A)) ≃* FundamentalGroup S a.val,
      ∀ w : FreeGroup A, E (PresentedGroup.mk _ w) =
        FundamentalGroup.map (coreInclusion d) a (B.symm w) := by
  obtain ⟨E,hE⟩ := actual_quotient_equivalence d a q
  have he : (Subgroup.normalClosure {meridian d a q}).map B.toMonoidHom =
      Subgroup.normalClosure {B (meridian d a q)} := by
    rw [Subgroup.map_normalClosure _ _ B.surjective]
    simp only [image_singleton,MulEquiv.coe_toMonoidHom]
  let Q := QuotientGroup.congr (Subgroup.normalClosure {meridian d a q})
    (Subgroup.normalClosure {B (meridian d a q)}) B he
  refine ⟨Q.symm.trans E,?_⟩
  intro w
  have hQ : Q (QuotientGroup.mk (B.symm w)) = PresentedGroup.mk _ w := by
    change QuotientGroup.mk (B (B.symm w)) = _
    rw [B.apply_symm_apply]
    rfl
  change E (Q.symm (PresentedGroup.mk _ w)) = _
  rw [← hQ,Q.symm_apply_apply]
  exact hE _

end RauzyN4.SurfaceDiskUniversalProperty

import RauzyN4.SurfacePresentationReturn

/-! Perfect-subgroup exclusion for the actual model, for arbitrary cardinal
rank and without any finite-generation condition on the tested subgroup. -/
noncomputable section
namespace RauzyN4.FreeKernelPerfectExclusion
open EndImageFillingGoal OriginalKernelImageDetection SurfaceFreeShift
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- Restriction along a proved injection, not an assumed faithful detector. -/
theorem noPerfect_of_injective {K G : Type*} [Group K] [Group G]
    (f : K →* G) (hf : Function.Injective f) (hG : NoPerfectSubgroups G) :
    NoPerfectSubgroups K := by
  intro H hH
  apply le_antisymm _ bot_le
  intro x hx
  change x = 1
  have hz := perfect_hom_eq_one (subgroup_perfect H hH) hG (f.comp H.subtype)
  have he : f x = 1 := congrArg (fun q : H →* G => q ⟨x,hx⟩) hz
  exact hf (he.trans (map_one f).symm)

theorem free_of_injective {K G : Type*} [Group K] [Group G] [IsFreeGroup G]
    (f : K →* G) (hf : Function.Injective f) : IsFreeGroup K := by
  let e : K ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h => hf (congrArg Subtype.val h), by
      rintro ⟨y,⟨x,rfl⟩⟩
      exact ⟨x,rfl⟩⟩
  exact IsFreeGroup.ofMulEquiv e.symm

theorem noPerfect_extension {G Q : Type*} [Group G] [Group Q]
    (q : G →* Q) (hQ : NoPerfectSubgroups Q) (hK : NoPerfectSubgroups q.ker) :
    NoPerfectSubgroups G := by
  intro H hH
  have hperfect := subgroup_perfect H hH
  have hq := perfect_hom_eq_one hperfect hQ (q.comp H.subtype)
  let lift : H →* q.ker := {
    toFun x := ⟨x.val,congrArg (fun f : H →* Q => f x) hq⟩
    map_one' := Subtype.ext rfl
    map_mul' x y := Subtype.ext rfl }
  have hl := perfect_hom_eq_one hperfect hK lift
  apply le_antisymm _ bot_le
  intro x hx
  change x = 1
  exact congrArg (fun f : H →* q.ker => (f ⟨x,hx⟩).val) hl

/-- First coordinate is multiplicative on the actual projection kernel. -/
def kernelLeft {N Q : Type*} [Group N] [Group Q] (phi : Q →* MulAut N) :
    (SemidirectProduct.rightHom : N ⋊[phi] Q →* Q).ker →* N where
  toFun x := x.val.left
  map_one' := rfl
  map_mul' x y := by
    have hx : x.val.right = 1 := x.property
    change x.val.left * phi x.val.right y.val.left = x.val.left * y.val.left
    rw [hx,map_one]
    rfl

theorem kernelLeft_injective {N Q : Type*} [Group N] [Group Q]
    (phi : Q →* MulAut N) : Function.Injective (kernelLeft phi) := by
  intro x y h
  apply Subtype.ext
  apply SemidirectProduct.ext
  · exact h
  · exact x.property.trans y.property.symm

theorem model_noPerfect {A : Type*} (twisted : Bool) (w : FreeGroup A) :
    NoPerfectSubgroups (Model twisted w) := by
  apply noPerfect_extension (SemidirectProduct.rightHom : Model twisted w →* Multiplicative ℤ)
    (noPerfectSubgroups_of_solvable (Multiplicative ℤ))
  exact noPerfect_of_injective (kernelLeft (action twisted w))
    (kernelLeft_injective _) (FreeTargetImageDetection.noPerfectSubgroups_of_free (F A))

/-- Unconditional theorem about the literal presented quotient. -/
theorem original_frozen_goal : SurfacePresentationGoal.FrozenSurfacePresentationGoal := by
  intro A twisted w
  exact noPerfect_of_injective (SurfacePresentationMaps.intoModel twisted w)
    (SurfacePresentationReturn.intoModel_injective twisted w) (model_noPerfect twisted w)

end RauzyN4.FreeKernelPerfectExclusion

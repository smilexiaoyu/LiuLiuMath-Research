import RauzyN4.FreeKernelPerfectExclusion

/-! The free kernel belongs to the original literal presentation, and the
integer quotient has an internally produced section. -/
noncomputable section
namespace RauzyN4.SurfacePresentationKernel
open SurfacePresentationGoal SurfaceFreeShift SurfacePresentationMaps
open SurfacePresentationReturn GroupIntertwining FreeKernelPerfectExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {A : Type*} (twisted : Bool) (w : FreeGroup A)

def exponent : SurfaceGroup twisted w →* Multiplicative ℤ :=
  (SemidirectProduct.rightHom : Model twisted w →* Multiplicative ℤ).comp (intoModel twisted w)

@[simp] theorem exponent_sourceT : exponent twisted w (sourceT twisted w) = Multiplicative.ofAdd 1 := by
  simp [exponent,sourceT,intoModel_of,modelGenerator,T]

def sectionMap : Multiplicative ℤ →* SurfaceGroup twisted w := cyclicHom (sourceT twisted w)

theorem section_equation : (exponent twisted w).comp (sectionMap twisted w) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro n
  change exponent twisted w (sourceT twisted w ^ Multiplicative.toAdd n) = n
  rw [map_zpow,exponent_sourceT]
  change (Multiplicative.toAdd n) • (1 : ℤ) = Multiplicative.toAdd n
  simp

def kernelIntoModel : (exponent twisted w).ker →*
    (SemidirectProduct.rightHom : Model twisted w →* Multiplicative ℤ).ker where
  toFun x := ⟨intoModel twisted w x.val,x.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

theorem kernelIntoModel_injective : Function.Injective (kernelIntoModel twisted w) := by
  intro x y h
  apply Subtype.ext
  exact intoModel_injective twisted w (congrArg Subtype.val h)

theorem original_kernel_free : IsFreeGroup (exponent twisted w).ker :=
  free_of_injective ((kernelLeft (action twisted w)).comp (kernelIntoModel twisted w))
    ((kernelLeft_injective _).comp (kernelIntoModel_injective twisted w))

theorem original_frozen_goal : FrozenSurfaceKernelGoal := by
  intro A twisted w
  refine ⟨exponent twisted w,?_,original_kernel_free twisted w,
    sectionMap twisted w,section_equation twisted w⟩
  intro n
  exact ⟨sectionMap twisted w n,DFunLike.congr_fun (section_equation twisted w) n⟩

end RauzyN4.SurfacePresentationKernel

import RauzyN4.FreeCocycleNormalForm

/-! Kernel freeness for a free product evaluation faithful on every factor.
An explicit cocycle embeds the ACTUAL kernel into a free group; the paid
Nielsen-Schreier theorem then supplies a free basis. No finite-rank claim. -/
noncomputable section
open Monoid Set
namespace RauzyN4.FaithfulCoproductKernelFree
open FaithfulFactorCocycle FreeCocycleNormalForm
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {I G:Type*}[Group G]{H:I→Type*}[∀i,Group (H i)]
variable (f:∀i,H i→*G)

def kernelCode:(CoprodI.lift f).ker→*FreeTarget I G where
  toFun x:=(representation f x.val).left
  map_one':=by change (representation f 1).left=1;rw [map_one];rfl
  map_mul' x y:=by
    have hx:(representation f x.val).right=1:=(right_is_evaluation f x.val).trans x.property
    change (representation f (x.val*y.val)).left=
      (representation f x.val).left*(representation f y.val).left
    rw [map_mul,SemidirectProduct.mul_left,hx]
    change _*shift (1:G) _=_
    rw [shift_one]

theorem kernelCode_injective (hf:∀i,Function.Injective (f i)) :
    Function.Injective (kernelCode f) := by
  intro x y hxy
  apply Subtype.ext
  apply representation_injective f hf
  apply SemidirectProduct.ext
  · exact hxy
  · rw [right_is_evaluation,right_is_evaluation,x.property,y.property]

theorem kernel_isFree (hf:∀i,Function.Injective (f i)) : IsFreeGroup (CoprodI.lift f).ker := by
  let e:(CoprodI.lift f).ker≃*(kernelCode f).range:=MulEquiv.ofBijective (kernelCode f).rangeRestrict
    ⟨fun x y h=>kernelCode_injective f hf (congrArg Subtype.val h),by
      rintro ⟨y,⟨x,rfl⟩⟩;exact ⟨x,rfl⟩⟩
  letI:IsFreeGroup (FreeTarget I G):=inferInstance
  letI:IsFreeGroup (kernelCode f).range:=inferInstance
  exact IsFreeGroup.ofMulEquiv e.symm

theorem kernel_meets_factor_trivially (hf:∀i,Function.Injective (f i))(i:I)(x:H i) :
    CoprodI.of x∈(CoprodI.lift f).ker ↔ x=1 := by
  change f i x=1 ↔ x=1
  exact (hf i).eq_iff' (map_one (f i))

theorem kernel_meets_conjugate_factor_trivially (hf:∀i,Function.Injective (f i))
    (w:CoprodI H)(i:I)(x:H i) :
    w*CoprodI.of x*w⁻¹∈(CoprodI.lift f).ker ↔ x=1 := by
  change CoprodI.lift f (w*CoprodI.of x*w⁻¹)=1 ↔ x=1
  simp only [map_mul,map_inv,CoprodI.lift_of]
  constructor
  · intro h
    apply hf i
    rw [map_one]
    have hh:CoprodI.lift f w*(f i x)*(CoprodI.lift f w)⁻¹=1:=h
    have hc:=congrArg (fun g:G=>(CoprodI.lift f w)⁻¹*g*(CoprodI.lift f w)) hh
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using hc
  · intro h;rw [h,map_one,mul_one,mul_inv_cancel]

end RauzyN4.FaithfulCoproductKernelFree

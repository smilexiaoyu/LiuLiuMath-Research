import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Tactic

/-! An explicit free-group cocycle for a family of faithful factor maps.
The right projection is the given evaluation. The left projection records
reduced factor changes and will embed the evaluation kernel in a free group.
No Kurosh theorem or topology hypothesis is used as an input. -/
noncomputable section
open Monoid Set
namespace RauzyN4.FaithfulFactorCocycle
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {I G:Type*}[Group G]
abbrev LetterGroups (I:Type*) (G:Type*) := fun _:I=>FreeGroup G
abbrev FreeTarget (I:Type*) (G:Type*) := CoprodI (LetterGroups I G)

def shift (g:G):FreeTarget I G→*FreeTarget I G :=
  CoprodI.lift (fun i:I=>(CoprodI.of (i:=i)).comp (FreeGroup.map (fun x:G=>g*x)))

@[simp] theorem shift_of (g:G)(i:I)(w:FreeGroup G) :
    shift g (CoprodI.of (i:=i) w)=CoprodI.of (i:=i) (FreeGroup.map (fun x:G=>g*x) w) :=
  CoprodI.lift_of _ _

theorem shift_mul (g h:G)(x:FreeTarget I G) : shift (g*h) x=shift g (shift h x) := by
  have e:shift (I:=I) (g*h)=(shift g).comp (shift h):=by
    ext i y
    simp only [MonoidHom.comp_apply,shift_of,FreeGroup.map.of,mul_assoc]
  exact DFunLike.congr_fun e x

theorem shift_one (x:FreeTarget I G) : shift (1:G) x=x := by
  have e:shift (I:=I) (1:G)=MonoidHom.id (FreeTarget I G):=by
    apply CoprodI.ext_hom
    intro i
    apply FreeGroup.ext_hom
    intro y
    change shift (1:G) (CoprodI.of (i:=i) (FreeGroup.of y))=CoprodI.of (i:=i) (FreeGroup.of y)
    rw [shift_of,FreeGroup.map.of,one_mul]
  exact DFunLike.congr_fun e x

def shiftAut (g:G):MulAut (FreeTarget I G) where
  toFun:=shift g
  invFun:=shift g⁻¹
  left_inv x:=by rw [←shift_mul,inv_mul_cancel,shift_one]
  right_inv x:=by rw [←shift_mul,mul_inv_cancel,shift_one]
  map_mul':=(shift g).map_mul

def action : G→*MulAut (FreeTarget I G) where
  toFun:=shiftAut
  map_one':=by ext x;exact shift_one x
  map_mul' g h:=by ext x;exact shift_mul g h x

variable {H:I→Type*}[∀i,Group (H i)](f:∀i,H i→*G)

def factor (i:I):H i→*(FreeTarget I G ⋊[action] G) where
  toFun h:=⟨CoprodI.of (i:=i) ((FreeGroup.of (1:G))⁻¹*FreeGroup.of (f i h)),f i h⟩
  map_one':=by ext <;> simp
  map_mul' h k:=by
    apply SemidirectProduct.ext
    · change CoprodI.of (i:=i) ((FreeGroup.of (1:G))⁻¹*FreeGroup.of (f i (h*k)))=
        CoprodI.of (i:=i) ((FreeGroup.of (1:G))⁻¹*FreeGroup.of (f i h))*
          shift (f i h) (CoprodI.of (i:=i) ((FreeGroup.of (1:G))⁻¹*FreeGroup.of (f i k)))
      simp only [map_mul,shift_of,map_inv,FreeGroup.map.of,mul_one]
      group
    · exact (f i).map_mul h k

def representation:CoprodI H→*(FreeTarget I G ⋊[action] G):=CoprodI.lift (factor f)

@[simp] theorem representation_of (i:I)(h:H i):
    representation f (CoprodI.of h)=factor f i h:=CoprodI.lift_of _ _

theorem right_is_evaluation (x:CoprodI H):
    (representation f x).right=CoprodI.lift f x := by
  have e:(SemidirectProduct.rightHom).comp (representation f)=CoprodI.lift f:=by
    ext i h;rfl
  exact DFunLike.congr_fun e x

end RauzyN4.FaithfulFactorCocycle

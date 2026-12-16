import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Exact kernel of a factorwise quotient of free products. This ensures
that normalization removes ONLY relations internal to the changed factors,
not arbitrary mixed relations. The proof uses quotient universal properties. -/
noncomputable section
open Monoid Set
namespace RauzyN4.CoproductQuotientKernel
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {I:Type*}{A B:I→Type*}[∀i,Group (A i)][∀i,Group (B i)]
variable (q:∀i,A i→*B i)

def quotientMap:CoprodI A→*CoprodI B:=
  CoprodI.lift (fun i=>(CoprodI.of (i:=i)).comp (q i))
def internalRelations:Set (CoprodI A):=
  {w | ∃i:I, ∃x:A i, x∈(q i).ker ∧ CoprodI.of x=w}

theorem kernel_exact_normalClosure (hq:∀i,Function.Surjective (q i)) :
    (quotientMap q).ker=Subgroup.normalClosure (internalRelations q) := by
  let N:=Subgroup.normalClosure (internalRelations q)
  have hN:N≤(quotientMap q).ker:=Subgroup.normalClosure_le_normal (by
    rintro w ⟨i,x,hx,rfl⟩
    change CoprodI.of (i:=i) (q i x)=1
    rw [show q i x=1 from hx,map_one])
  have hkill(i:I):(q i).ker≤((QuotientGroup.mk' N).comp (CoprodI.of (i:=i))).ker:=by
    intro x hx
    change QuotientGroup.mk (CoprodI.of x)=1
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i,x,hx,rfl⟩)
  let lifted(i:I):B i→*(CoprodI A⧸N):=
    (q i).liftOfSurjective (hq i) ⟨(QuotientGroup.mk' N).comp (CoprodI.of (i:=i)),hkill i⟩
  have hl(i:I):(lifted i).comp (q i)=(QuotientGroup.mk' N).comp (CoprodI.of (i:=i)):=
    congrArg Subtype.val (((q i).liftOfSurjective (hq i)).symm_apply_apply
      ⟨(QuotientGroup.mk' N).comp (CoprodI.of (i:=i)),hkill i⟩)
  let back:CoprodI B→*(CoprodI A⧸N):=CoprodI.lift lifted
  have he:back.comp (quotientMap q)=QuotientGroup.mk' N:=by
    apply CoprodI.ext_hom
    intro i
    ext x
    exact DFunLike.congr_fun (hl i) x
  apply le_antisymm _ hN
  intro x hx
  apply (QuotientGroup.eq_one_iff _).mp
  change (QuotientGroup.mk' N) x=1
  rw [←he,MonoidHom.comp_apply,show quotientMap q x=1 from hx,map_one]

end RauzyN4.CoproductQuotientKernel

import RauzyN4.FaithfulFactorCocycle

/-! Reduced-word proof that the cocycle detects every nonidentity source
word when each factor map is injective. Unlike the target evaluation,
this representation does not discard cross-factor relations. -/
noncomputable section
open Monoid Set
namespace RauzyN4.FreeCocycleNormalForm
open FaithfulFactorCocycle
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {I G:Type*}[Group G]

def shiftFree (g:G):MulAut (FreeGroup G) where
  toFun:=FreeGroup.map (fun x:G=>g*x)
  invFun:=FreeGroup.map (fun x:G=>g⁻¹*x)
  left_inv x:=by
    have e:(FreeGroup.map (fun y:G=>g⁻¹*y)).comp (FreeGroup.map (fun y:G=>g*y))=
        MonoidHom.id (FreeGroup G):=by ext y;simp only [MonoidHom.comp_apply,MonoidHom.id_apply,FreeGroup.map.of,inv_mul_cancel_left,mul_inv_cancel_left]
    exact DFunLike.congr_fun e x
  right_inv x:=by
    have e:(FreeGroup.map (fun y:G=>g*y)).comp (FreeGroup.map (fun y:G=>g⁻¹*y))=
        MonoidHom.id (FreeGroup G):=by ext y;simp only [MonoidHom.comp_apply,MonoidHom.id_apply,FreeGroup.map.of,inv_mul_cancel_left,mul_inv_cancel_left]
    exact DFunLike.congr_fun e x
  map_mul':=(FreeGroup.map _).map_mul

theorem exists_shift_word (g:G){i j:I}(w:CoprodI.NeWord (LetterGroups I G) i j):
    ∃v:CoprodI.NeWord (LetterGroups I G) i j,v.prod=shift g w.prod := by
  induction w with
  | singleton x hx=>
    refine ⟨.singleton (shiftFree g x)
      (fun h=>hx ((shiftFree g).injective (h.trans (map_one (shiftFree g)).symm))),?_⟩
    simp [shiftFree,shift_of]
  | append u h v ihu ihv=>
    obtain ⟨a,ha⟩:=ihu
    obtain ⟨b,hb⟩:=ihv
    exact ⟨.append a h b,by simp only [CoprodI.NeWord.append_prod,map_mul,ha,hb]⟩

noncomputable def shiftWord (g:G){i j:I}(w:CoprodI.NeWord (LetterGroups I G) i j):
    CoprodI.NeWord (LetterGroups I G) i j:=Classical.choose (exists_shift_word g w)

theorem shiftWord_prod (g:G){i j:I}(w:CoprodI.NeWord (LetterGroups I G) i j):
    (shiftWord g w).prod=shift g w.prod:=Classical.choose_spec (exists_shift_word g w)

theorem nonempty_prod_ne_one {J:Type*}(A:J→Type*)[∀j,Group (A j)]
    {i j:J}(w:CoprodI.NeWord A i j) : w.prod≠1 := by
  classical
  intro h
  have he:w.toWord=CoprodI.Word.empty:=by
    have hp:w.toWord.prod=(CoprodI.Word.empty:CoprodI.Word A).prod:=h
    exact (CoprodI.Word.equiv (M:=A)).symm.injective hp
  have hh:w.toList=[]:=congrArg CoprodI.Word.toList he
  exact w.toList_ne_nil hh

variable {H:I→Type*}[∀i,Group (H i)](f:∀i,H i→*G)(hf:∀i,Function.Injective (f i))
include hf

theorem delta_ne_one (i:I)(h:H i)(hn:h≠1) :
    (FreeGroup.of (1:G))⁻¹*FreeGroup.of (f i h)≠1 := by
  intro he
  have hh:FreeGroup.of (f i h)=FreeGroup.of (1:G):=(inv_mul_eq_one.mp he).symm
  exact hn (hf i ((FreeGroup.of_injective hh).trans (map_one (f i)).symm))

theorem left_is_nonempty_word {i j:I}(w:CoprodI.NeWord H i j):
    ∃v:CoprodI.NeWord (LetterGroups I G) i j,v.prod=(representation f w.prod).left := by
  induction w with
  | @singleton i h hn=>
    refine ⟨.singleton ((FreeGroup.of (1:G))⁻¹*FreeGroup.of (f i h)) (delta_ne_one f hf i h hn),?_⟩
    simp only [CoprodI.NeWord.prod_singleton,representation_of]
    rfl
  | append u h v ihu ihv=>
    obtain ⟨a,ha⟩:=ihu
    obtain ⟨b,hb⟩:=ihv
    refine ⟨.append a h (shiftWord (representation f u.prod).right b),?_⟩
    rw [CoprodI.NeWord.append_prod,CoprodI.NeWord.append_prod,map_mul,SemidirectProduct.mul_left,
      shiftWord_prod,ha,hb]
    rfl

theorem left_ne_one_of_ne_one (x:CoprodI H)(hx:x≠1) : (representation f x).left≠1 := by
  classical
  let w:CoprodI.Word H:=CoprodI.Word.equiv x
  have he:w.prod=x:=(CoprodI.Word.equiv (M:=H)).symm_apply_apply x
  have hn:w≠CoprodI.Word.empty:=fun h=>hx (he.symm.trans (congrArg CoprodI.Word.prod h))
  obtain ⟨i,j,v,hv⟩:=CoprodI.NeWord.of_word w hn
  have hvx:v.prod=x:=(congrArg CoprodI.Word.prod hv).trans he
  obtain ⟨a,ha⟩:=left_is_nonempty_word f hf v
  rw [hvx] at ha
  exact fun hz=>nonempty_prod_ne_one (LetterGroups I G) a (ha.trans hz)

theorem representation_injective : Function.Injective (representation f) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  by_contra hne
  exact left_ne_one_of_ne_one f hf x hne (congrArg SemidirectProduct.left hx)

end RauzyN4.FreeCocycleNormalForm

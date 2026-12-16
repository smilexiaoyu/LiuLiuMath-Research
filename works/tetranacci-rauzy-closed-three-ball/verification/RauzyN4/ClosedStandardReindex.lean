import RauzyN4.StandardSurfaceModels

/-! Explicit alphabet reindexing between the actual full polygon words and
the previously accepted leading-block algebraic models. No change of target
group definitions, and no topological presentation assumption. -/
noncomputable section
open Set
namespace RauzyN4.ClosedStandardReindex
open StandardSurfaceModels SurfacePresentationGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def handleAlphabet (g : ℕ) : (Fin (g+1) × Bool) ≃ (Bool ⊕ (Fin g × Bool)) where
  toFun x := Fin.cases (Sum.inl x.2) (fun i => Sum.inr (i,x.2)) x.1
  invFun x := match x with
    | Sum.inl a => (0,a)
    | Sum.inr (i,a) => (i.succ,a)
  left_inv := by
    rintro ⟨i,a⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  right_inv := by
    intro x
    cases x with
    | inl a => rfl
    | inr x => rcases x with ⟨i,a⟩;rfl

@[simp] theorem handleAlphabet_zero (g : ℕ) (a : Bool) :
    handleAlphabet g (0,a) = Sum.inl a := rfl
@[simp] theorem handleAlphabet_succ (g : ℕ) (i : Fin g) (a : Bool) :
    handleAlphabet g (i.succ,a) = Sum.inr (i,a) := rfl

def crosscapAlphabet (g : ℕ) : Fin (g+2) ≃ (Bool ⊕ Fin g) where
  toFun i := Fin.cases (Sum.inl false)
    (fun j => Fin.cases (Sum.inl true) (fun k => Sum.inr k) j) i
  invFun x := match x with
    | Sum.inl false => 0
    | Sum.inl true => 1
    | Sum.inr i => i.succ.succ
  left_inv := by
    intro i
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl
  right_inv := by
    intro x
    cases x with
    | inl a => cases a <;> rfl
    | inr i => rfl

@[simp] theorem crosscapAlphabet_zero (g : ℕ) : crosscapAlphabet g 0 = Sum.inl false := rfl
@[simp] theorem crosscapAlphabet_one (g : ℕ) : crosscapAlphabet g 1 = Sum.inl true := rfl
@[simp] theorem crosscapAlphabet_succ_succ (g : ℕ) (i : Fin g) :
    crosscapAlphabet g i.succ.succ = Sum.inr i := rfl

theorem handle_word_reindex (g : ℕ) :
    FreeGroup.freeGroupCongr (handleAlphabet g) (handleWord (g+1)) = relator false (handleWord g) := by
  unfold handleWord
  rw [List.ofFn_succ,List.prod_cons]
  simp [FreeGroup.freeGroupCongr_apply,relator,SurfacePresentationGoal.t,SurfacePresentationGoal.b,
    extras,map_list_prod,List.map_ofFn,Function.comp_def]

theorem crosscap_word_reindex (g : ℕ) :
    FreeGroup.freeGroupCongr (crosscapAlphabet g) (crosscapWord (g+2)) = squareRelator (crosscapWord g) := by
  unfold crosscapWord
  rw [List.ofFn_succ,List.prod_cons]
  rw [List.ofFn_succ,List.prod_cons]
  simp [FreeGroup.freeGroupCongr_apply,squareRelator,SurfacePresentationGoal.t,SurfacePresentationGoal.b,
    extras,map_list_prod,List.map_ofFn,Function.comp_def,mul_assoc]

def orientable (g : ℕ) : PresentedGroup ({handleWord (g+1)}:Set (FreeGroup (Fin (g+1) × Bool))) ≃*
    StandardSurfaceModels.Orientable g := by
  let E := PresentedGroup.equivPresentedGroup ({handleWord (g+1)}:Set (FreeGroup (Fin (g+1) × Bool)))
    (handleAlphabet g)
  have h : FreeGroup.freeGroupCongr (handleAlphabet g) '' ({handleWord (g+1)}:Set (FreeGroup (Fin (g+1) × Bool))) =
      ({relator false (handleWord g)}:Set (FreeGroup (Bool ⊕ (Fin g × Bool)))) := by
    rw [Set.image_singleton,handle_word_reindex]
  exact E.trans (QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure h))

def nonorientable (g : ℕ) : PresentedGroup ({crosscapWord (g+2)}:Set (FreeGroup (Fin (g+2)))) ≃*
    StandardSurfaceModels.Nonorientable g := by
  let E := PresentedGroup.equivPresentedGroup ({crosscapWord (g+2)}:Set (FreeGroup (Fin (g+2))))
    (crosscapAlphabet g)
  have h : FreeGroup.freeGroupCongr (crosscapAlphabet g) '' ({crosscapWord (g+2)}:Set (FreeGroup (Fin (g+2)))) =
      ({squareRelator (crosscapWord g)}:Set (FreeGroup (Bool ⊕ Fin g))) := by
    rw [Set.image_singleton,crosscap_word_reindex]
  exact E.trans (QuotientGroup.quotientMulEquivOfEq (congrArg Subgroup.normalClosure h))

end RauzyN4.ClosedStandardReindex

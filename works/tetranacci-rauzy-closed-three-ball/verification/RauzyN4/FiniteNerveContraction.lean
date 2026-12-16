import RauzyN4.FiniteNerveFold

/-! A finite checked vertex-deletion list constructs a genuine contraction
of the complete nerve realization. Acyclic homology alone is not used. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.NerveCollapse
set_option maxHeartbeats 3000000
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem singleton_value (v : V) (x : realization ({{v}} : Faces V)) : x.val=vertex v := by
  obtain ⟨s,hs,hn,hm,hz⟩ := x.property
  have hs' : s={v} := Finset.mem_singleton.mp hs
  subst s
  have hv : x.val v=1 := by
    calc
      x.val v = ∑ w,x.val w := by
        symm
        exact Finset.sum_eq_single v (fun b _ hb => hz b (by simpa using hb)) (by simp)
      _ = 1 := hm
  funext w
  by_cases hw : w=v
  · subst w;simpa [vertex] using hv
  · simpa [vertex,hw] using hz w (by simpa using hw)

theorem singleton_contractible (v : V) : ContractibleSpace (realization ({{v}} : Faces V)) := by
  let c : realization ({{v}} : Faces V) := ⟨vertex v,vertex_mem (by simp)⟩
  let H : (ContinuousMap.id (realization ({{v}} : Faces V))).Homotopy
      (ContinuousMap.const _ c) := {
    toFun := fun tx => tx.2
    continuous_toFun := continuous_snd
    map_zero_left := fun _ => rfl
    map_one_left := fun x => Subtype.ext (singleton_value v x) }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨c,⟨H⟩⟩

theorem step_contractible {F : Faces V} {a b : V} (h : StepOK F a b)
    (hc : ContractibleSpace (realization (remove F a))) : ContractibleSpace (realization F) := by
  obtain ⟨y,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp hc
  let I := includeMap F a
  let R := foldMap h
  let G : (I.comp R).Homotopy (ContinuousMap.const _ (I y)) := {
    toFun tx := I (H (tx.1,R tx.2))
    continuous_toFun := I.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (R.continuous.comp continuous_snd)))
    map_zero_left := by intro x;simpa using congrArg I (H.apply_zero (R x))
    map_one_left := by intro x;simpa using congrArg I (H.apply_one (R x)) }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨I y,⟨(foldHomotopy h).trans G⟩⟩

/-- Scan only faces actually in F, using a nondependent multiset decision.
No noncomputable Finset.toList conversion or powerset enumeration is used. -/
def stepCheck (F : Faces V) (a b : V) : Bool :=
  letI : Decidable (∀ s∈F,a∈s → insert b s∈F ∧ (insert b s).erase a∈F) :=
    Multiset.decidableForallMultiset (m := F.val)
  decide (a≠b) && decide (∀ s∈F,a∈s → insert b s∈F ∧ (insert b s).erase a∈F)

theorem stepCheck_sound {F : Faces V} {a b : V} (h : stepCheck F a b=true) : StepOK F a b := by
  letI : Decidable (∀ s∈F,a∈s → insert b s∈F ∧ (insert b s).erase a∈F) :=
    Multiset.decidableForallMultiset (m := F.val)
  obtain ⟨hne,hfaces⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨of_decide_eq_true hne,of_decide_eq_true hfaces⟩

def check : Faces V → V → List (V × V) → Bool
  | F,v,[] => decide (F={{v}})
  | F,v,(a,b)::L => stepCheck F a b && check (remove F a) v L

theorem check_sound (F : Faces V) (v : V) (L : List (V × V))
    (h : check F v L=true) : ContractibleSpace (realization F) := by
  induction L generalizing F with
  | nil =>
    have he : F={{v}} := of_decide_eq_true h
    rw [he]
    exact singleton_contractible v
  | cons p L ih =>
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
    exact step_contractible (stepCheck_sound ha) (ih _ hb)

structure Certificate (F : Faces V) where
  point : V
  steps : List (V × V)
  checked : check F point steps=true

theorem Certificate.contractible {F : Faces V} (C : Certificate F) :
    ContractibleSpace (realization F) := check_sound F C.point C.steps C.checked

end RauzyN4.NerveCollapse

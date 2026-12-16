import RauzyN4.RootConnectedData

/-! Full-set equations for the root carriers. All finite children are absorbed
only after their complete point sets and actual receiving carriers are proved. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 6000000

def pairSet (i : Fin 14) : Set R4 := familySet (pairPositions i)

theorem pairSet_compact (i : Fin 14) : IsCompact (pairSet i) := familySet_isCompact (pairPositions_zero i)

theorem pairSet_subset_tile (i : Fin 14) : pairSet i ⊆ originalTile := familySet_subset_tile (pairPositions_zero i)

theorem pairSet_plane (i : Fin 14) : pairSet i ⊆ stablePlane := (pairSet_subset_tile i).trans originalTile_subset_plane

theorem pairSet_eq (i : Fin 14) : pairSet i=originalTile ∩ shiftedSet (pairVector i) := by
  ext x
  constructor
  · intro hx
    exact ⟨pairSet_subset_tile i hx,hx 1⟩
  · rintro ⟨hx,hq⟩ j
    fin_cases j <;> simpa [pairPositions,shiftedSet_zero] using (by assumption)

theorem pairSet_step (i : Fin 14) (x : R4) : x ∈ pairSet i ↔
    ∃ e : Fin 26,pairSource e=i ∧ ∃ y ∈ pairSet (pairTarget e),branchAffine (pairLabel e) y=x := by
  constructor
  · intro hx
    obtain ⟨e,he,hd⟩ := pair_complete i _ (sourceDigits_valid (pairPositions_valid i) hx)
    have hm := pairBranch_match e
    rw [he,hd] at hm
    obtain ⟨y,hy,hxy⟩ := branch_forward (pairPositions_zero i) hx hm
    exact ⟨e,he,y,hy,hxy⟩
  · rintro ⟨e,he,y,hy,rfl⟩
    have hh := branch_reverse (pairBranch_match e) ⟨y,hy,rfl⟩
    rwa [he] at hh

theorem root_branch_thirdPoint (l p : Z4) :
    branchAffine l (thirdPoint p)=thirdPoint ((l+l+l)+integerM p) := by
  rw [thirdPoint_add,thirdPoint_triple,thirdPoint_integerM]
  rfl

theorem pair_reference_mem (i : Fin 14) (a b : Fin 22)
    (h : witnessNum a-(pairVector i+pairVector i+pairVector i)=witnessNum b) :
    thirdPoint (witnessNum a) ∈ pairSet i := by
  rw [pairSet_eq]
  refine ⟨reference_witness_mem a,?_⟩
  have hh := congrArg thirdPoint h
  rw [thirdPoint_sub,thirdPoint_triple] at hh
  change thirdPoint (witnessNum a)-proj (pairVector i) ∈ originalTile
  rw [hh]
  exact reference_witness_mem b

theorem pairSet_nonempty (i : Fin 14) : (pairSet i).Nonempty := by
  obtain ⟨a,b,h⟩ := pair_nonempty_witness i
  exact ⟨_,pair_reference_mem i a b h⟩

theorem finitePairPoint_mem (i : Fin 4) (k : Fin 2) :
    thirdPoint (finitePairPoint i k) ∈ pairSet (finitePair i) := by
  obtain ⟨a,b,ha,hb⟩ := finite_pair_witness i k
  rw [ha]
  apply pair_reference_mem _ a b
  rwa [← ha]

theorem shiftedSet_of_A3 {q : Z4} (hq : IsA3 q) : shiftedSet q=translatedTile q := by
  unfold shiftedSet translatedTile
  have hp : proj q=latticeVec q := P_eq_self (latticeVec_mem hq)
  rw [hp]

theorem pairBalanced_subsingleton (i : Fin 3) : (pairSet (finitePair i.succ)).Subsingleton := by
  have hb := (pair_balanced_info i).1
  have ha := (eighteen_a3_ne_zero (balanced_subset_eighteen hb)).1
  rw [pairSet_eq,shiftedSet_of_A3 ha]
  exact balanced_contact_subsingleton hb

theorem pairBalanced_eq (i : Fin 3) :
    pairSet (finitePair i.succ)={thirdPoint (finitePairPoint i.succ 0)} := by
  ext x
  constructor
  · intro hx
    exact pairBalanced_subsingleton i hx (finitePairPoint_mem i.succ 0)
  · rintro rfl
    exact finitePairPoint_mem i.succ 0

theorem finitePair_exact (i : Fin 4) :
    pairSet (finitePair i)=Set.range (fun k : Fin 2 => thirdPoint (finitePairPoint i k)) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨e,he,y,hy,rfl⟩ := (pairSet_step (finitePair 0) x).mp hx
      have hh := pair_singleton_children e he
      rw [hh.1] at hy
      have h5 : pairSet 5={thirdPoint (finitePairPoint 1 0)} := pairBalanced_eq 0
      rw [h5] at hy
      have hey : y=thirdPoint (finitePairPoint 1 0) := hy
      obtain ⟨k,hk⟩ := hh.2
      rw [hey,root_branch_thirdPoint,hk]
      exact Set.mem_range_self k
    · rintro x ⟨k,rfl⟩
      exact finitePairPoint_mem 0 k
  · rw [pairBalanced_eq j]
    ext x
    constructor
    · rintro rfl
      exact Set.mem_range_self 0
    · rintro ⟨k,rfl⟩
      fin_cases k
      · rfl
      · exact congrArg thirdPoint (pair_balanced_info j).2.symm

def coreSet (i : Fin 10) : Set R4 := pairSet (corePair i)
def coreChild (i : Fin 10) (k : Fin 3) : Set R4 :=
  branchAffine (pairLabel (coreEdge i k)) '' coreSet (coreNext i k)

theorem coreChild_subset (i : Fin 10) (k : Fin 3) : coreChild i k ⊆ coreSet i := by
  rintro x ⟨y,hy,rfl⟩
  apply (pairSet_step _ _).mpr
  refine ⟨coreEdge i k,coreEdge_source i k,y,?_,rfl⟩
  rwa [coreEdge_target]

theorem discarded_child_absorbed (a : Fin 5) :
    branchAffine (pairLabel (absorptionCase a).2.1) '' pairSet (pairTarget (absorptionCase a).2.1) ⊆
      ⋃ k : Fin 3,coreChild (absorptionCase a).1 k := by
  rintro x ⟨y,hy,rfl⟩
  rw [absorption_target,finitePair_exact] at hy
  obtain ⟨p,rfl⟩ := hy
  let t := absorptionChoice a p
  have ha := absorption_arithmetic a p
  change _ ∧ _ at ha
  apply mem_iUnion.mpr
  refine ⟨t.1,thirdPoint (witnessNum t.2.1),?_,?_⟩
  · have hp := pair_reference_mem _ t.2.1 t.2.2 ha.2
    rwa [coreEdge_target] at hp
  · rw [root_branch_thirdPoint,root_branch_thirdPoint,ha.1]

theorem coreSet_children (i : Fin 10) : coreSet i=⋃ k : Fin 3,coreChild i k := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨e,he,y,hy,hxy⟩ := (pairSet_step _ x).mp hx
    rcases core_coverage_cases i e he with ⟨k,hk⟩|⟨a,hi,he'⟩
    · apply mem_iUnion.mpr
      refine ⟨k,y,?_,?_⟩
      · rw [← hk,coreEdge_target] at hy
        exact hy
      · rwa [hk]
    · have hh := discarded_child_absorbed a
      rw [hi,he'] at hh
      exact hh ⟨y,hy,hxy⟩
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact coreChild_subset i k hk

theorem core_children_join (i : Fin 10) (k : Fin 2) :
    (coreChild i k.castSucc ∩ coreChild i k.succ).Nonempty := by
  let t := coreJoin i k
  have h := coreJoin_arithmetic i k
  refine ⟨branchAffine (pairLabel (coreEdge i k.castSucc)) (thirdPoint (witnessNum t.1)),?_,?_⟩
  · refine ⟨_,?_,rfl⟩
    have hp := pair_reference_mem _ t.1 t.2.1 h.1
    rwa [coreEdge_target] at hp
  · refine ⟨thirdPoint (witnessNum t.2.2.1),?_,?_⟩
    · have hp := pair_reference_mem _ t.2.2.1 t.2.2.2 h.2.1
      rwa [coreEdge_target] at hp
    · rw [root_branch_thirdPoint,root_branch_thirdPoint,h.2.2]

end RauzyN4

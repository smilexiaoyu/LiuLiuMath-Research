import RauzyN4.ExclusiveObserver

/-! Generated finite exclusion words; checked by kernel reduction. -/
noncomputable section
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def exclusiveCarry : Fin 20 → Z4 := ![![-1,0,0,1],![-1,0,1,-1],![-1,0,1,0],![-1,1,-1,0],![-1,1,0,-1],![-1,1,0,0],![0,-1,0,1],![0,-1,1,-1],![0,-1,1,0],![0,0,-1,1],![0,0,1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,0,-1],![1,-1,0,0],![1,-1,0,1],![1,-1,1,0],![1,0,-1,0],![1,0,-1,1],![1,0,0,-1]]

def exclusiveWord : Fin 20 → PairWord := ![[(true,false),(false,false),(true,false),(false,true),(true,false),(true,false)],[(false,false),(false,false)],[(true,false),(true,false),(false,false),(false,false)],[(true,false),(false,true),(true,false),(false,true)],[(true,false),(false,true),(false,true)],[(true,false),(false,true),(false,false),(false,true),(true,false),(false,true),(false,true)],[(false,true),(false,false),(false,false)],[(false,true),(true,false),(false,true),(true,false),(false,true)],[(false,true),(true,false),(false,true),(false,true)],[(false,false),(false,true),(true,false),(false,true),(false,true)],[(false,false),(true,false),(false,true),(true,false),(true,false)],[(true,false),(false,true),(true,false),(true,false)],[(true,false),(false,true),(true,false),(false,true),(false,true)],[(true,false),(false,false),(false,false)],[(false,true),(true,false),(false,false),(true,false),(false,true),(true,false),(true,false)],[(false,true),(true,false),(true,false)],[(false,true),(true,false),(false,true),(false,true)],[(false,true),(false,true),(false,false),(false,false)],[(false,false),(false,false)],[(false,true),(false,false),(false,true),(true,false),(false,true),(false,true)]]

def rootExclusiveIndex : Fin 12 → Fin 20 := ![0,2,5,6,8,9,10,11,13,14,17,19]

theorem rootExclusiveIndex_binding : ∀ r,exclusiveCarry (rootExclusiveIndex r)=rootAt r := by decide

theorem exclusiveCarry_valid : ∀ i,exclusiveCarry i ∈ twentyEightCarries := by decide

theorem exclusiveWord_final_valid : ∀ i,wordCarry (exclusiveCarry i) (exclusiveWord i) ∈ twentyEightCarries := by decide

theorem exclusiveWord_checked : ∀ i,observe (exclusiveCarry i) (possibleThird (exclusiveCarry i)) (exclusiveWord i)=∅ := by decide

theorem exclusiveWord_length : ∀ i,(exclusiveWord i).length ≤ 7 := by decide

theorem carry_pair_lookup {q : Z4} (hq : q ∈ twentyEightCarries) : ∃ i : Fin 14,q=pairVector i ∨ q= -pairVector i := by
  simp only [twentyEightCarries,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide


def coreExclusiveIndex : Fin 10 → Fin 20 := ![10,11,12,13,14,15,16,17,18,19]

def coreReverses : Fin 10 → Fin 3 → Bool := ![![false,false,false],![false,false,false],![false,false,false],![false,false,false],![true,true,true],![true,true,true],![true,true,true],![true,true,true],![true,true,true],![true,true,true]]

theorem coreExclusiveIndex_binding : ∀ i,exclusiveCarry (coreExclusiveIndex i)=pairVector (corePair i) := by decide

theorem corePair_in_twentyEight : ∀ i,pairVector (corePair i) ∈ twentyEightCarries := by decide

theorem coreBranch_upper_position : ∀ i k,let e:=coreEdge i k;let q:=pairVector (corePair (coreNext i k));
  digitVector (pairBits e 0)=pairLabel e+integerM (if coreReverses i k then q else 0) := by decide

theorem coreBranch_next_carry : ∀ i k,let e:=coreEdge i k;let q:=pairVector (corePair (coreNext i k));
  carryNext (pairVector (corePair i)) (pairBits e 1) (pairBits e 0)=
    (if coreReverses i k then -q else q) := by decide

end RauzyN4

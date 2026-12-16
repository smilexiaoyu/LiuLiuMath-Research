import RauzyN4.ArcAtlasSemantics
import RauzyN4.BalancedContacts

noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def pairVector : Fin 14 → Z4 := ![![0,0,1,-1],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,0,-1],![1,-1,-1,1],![1,-1,0,0],![1,-1,0,1],![1,-1,1,-1],![1,-1,1,0],![1,0,-1,0],![1,0,-1,1],![1,0,0,-1],![1,1,-1,-1]]

def pairPositions (i : Fin 14) : Positions := ![0,pairVector i,0,0,0,0]

def pairSource : Fin 26 → Fin 14 := ![0,0,0,0,1,1,2,2,2,3,3,3,4,4,4,5,6,7,8,9,10,11,11,11,12,13]

def pairTarget : Fin 26 → Fin 14 := ![2,3,1,2,5,5,6,7,6,8,9,8,10,11,10,13,12,10,8,6,4,1,2,1,0,5]

def pairLabel : Fin 26 → Z4 := ![![0,0,0,0],![0,0,0,0],![1,0,0,0],![1,0,0,0],![0,0,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0],![1,0,0,0],![0,0,0,0],![0,0,0,0],![1,0,0,0],![1,-1,-1,1],![1,-1,0,0],![1,-1,0,1],![1,-1,1,-1],![1,-1,1,0],![1,0,-1,0],![1,0,-1,1],![1,0,-1,1],![2,0,-1,1],![1,0,0,-1],![1,0,0,0]]

def pairBits : Fin 26 → DigitChoice := ![![false,false,false,false,false,false],![false,true,false,false,false,false],![true,false,true,true,true,true],![true,true,true,true,true,true],![false,false,false,false,false,false],![true,true,true,true,true,true],![false,false,false,false,false,false],![false,true,false,false,false,false],![true,true,true,true,true,true],![false,false,false,false,false,false],![false,true,false,false,false,false],![true,true,true,true,true,true],![false,false,false,false,false,false],![false,true,false,false,false,false],![true,true,true,true,true,true],![true,false,true,true,true,true],![true,false,true,true,true,true],![true,false,true,true,true,true],![true,false,true,true,true,true],![true,false,true,true,true,true],![true,false,true,true,true,true],![false,false,false,false,false,false],![true,false,true,true,true,true],![true,true,true,true,true,true],![true,false,true,true,true,true],![true,false,true,true,true,true]]

theorem pairPositions_zero : ∀ i,pairPositions i 0=0 := by decide

theorem pairPositions_valid : ∀ s i j,pairPositions s i-pairPositions s j ∈ binaryCarries := by decide

theorem pairBranch_match : ∀ e,BranchMatch (pairPositions (pairSource e)) (pairBits e) (pairPositions (pairTarget e)) (pairLabel e) := by decide

private theorem pair_complete_0 : ∀ d,ValidDigits (pairPositions 0) d → ∃ e : Fin 26,pairSource e=0 ∧ pairBits e=d := by decide

private theorem pair_complete_1 : ∀ d,ValidDigits (pairPositions 1) d → ∃ e : Fin 26,pairSource e=1 ∧ pairBits e=d := by decide

private theorem pair_complete_2 : ∀ d,ValidDigits (pairPositions 2) d → ∃ e : Fin 26,pairSource e=2 ∧ pairBits e=d := by decide

private theorem pair_complete_3 : ∀ d,ValidDigits (pairPositions 3) d → ∃ e : Fin 26,pairSource e=3 ∧ pairBits e=d := by decide

private theorem pair_complete_4 : ∀ d,ValidDigits (pairPositions 4) d → ∃ e : Fin 26,pairSource e=4 ∧ pairBits e=d := by decide

private theorem pair_complete_5 : ∀ d,ValidDigits (pairPositions 5) d → ∃ e : Fin 26,pairSource e=5 ∧ pairBits e=d := by decide

private theorem pair_complete_6 : ∀ d,ValidDigits (pairPositions 6) d → ∃ e : Fin 26,pairSource e=6 ∧ pairBits e=d := by decide

private theorem pair_complete_7 : ∀ d,ValidDigits (pairPositions 7) d → ∃ e : Fin 26,pairSource e=7 ∧ pairBits e=d := by decide

private theorem pair_complete_8 : ∀ d,ValidDigits (pairPositions 8) d → ∃ e : Fin 26,pairSource e=8 ∧ pairBits e=d := by decide

private theorem pair_complete_9 : ∀ d,ValidDigits (pairPositions 9) d → ∃ e : Fin 26,pairSource e=9 ∧ pairBits e=d := by decide

private theorem pair_complete_10 : ∀ d,ValidDigits (pairPositions 10) d → ∃ e : Fin 26,pairSource e=10 ∧ pairBits e=d := by decide

private theorem pair_complete_11 : ∀ d,ValidDigits (pairPositions 11) d → ∃ e : Fin 26,pairSource e=11 ∧ pairBits e=d := by decide

private theorem pair_complete_12 : ∀ d,ValidDigits (pairPositions 12) d → ∃ e : Fin 26,pairSource e=12 ∧ pairBits e=d := by decide

private theorem pair_complete_13 : ∀ d,ValidDigits (pairPositions 13) d → ∃ e : Fin 26,pairSource e=13 ∧ pairBits e=d := by decide

theorem pair_complete (i : Fin 14) (d : DigitChoice) (hd : ValidDigits (pairPositions i) d) : ∃ e : Fin 26,pairSource e=i ∧ pairBits e=d := by
  fin_cases i

  · exact pair_complete_0 d hd

  · exact pair_complete_1 d hd

  · exact pair_complete_2 d hd

  · exact pair_complete_3 d hd

  · exact pair_complete_4 d hd

  · exact pair_complete_5 d hd

  · exact pair_complete_6 d hd

  · exact pair_complete_7 d hd

  · exact pair_complete_8 d hd

  · exact pair_complete_9 d hd

  · exact pair_complete_10 d hd

  · exact pair_complete_11 d hd

  · exact pair_complete_12 d hd

  · exact pair_complete_13 d hd

def corePair : Fin 10 → Fin 14 := ![0,2,3,4,6,7,9,10,11,12]

def coreEdge : Fin 10 → Fin 3 → Fin 26 := ![![0,1,3],![6,7,8],![10,10,10],![12,13,14],![16,16,16],![17,17,17],![19,19,19],![20,20,20],![22,22,22],![24,24,24]]

def coreNext : Fin 10 → Fin 3 → Fin 10 := ![![1,2,1],![4,5,4],![6,6,6],![7,8,7],![9,9,9],![7,7,7],![4,4,4],![3,3,3],![1,1,1],![0,0,0]]

theorem coreEdge_source : ∀ i k,pairSource (coreEdge i k)=corePair i := by decide

theorem coreEdge_target : ∀ i k,pairTarget (coreEdge i k)=corePair (coreNext i k) := by decide

def finitePair : Fin 4 → Fin 14 := ![1,5,8,13]

def finitePairPoint : Fin 4 → Fin 2 → Z4 := ![![![-2,1,-2,-2],![1,1,-2,-2]],![![1,-2,-2,1],![1,-2,-2,1]],![![1,-2,1,-2],![1,-2,1,-2]],![![1,1,-2,-2],![1,1,-2,-2]]]

theorem pair_balanced_info : ∀ i : Fin 3, pairVector (finitePair i.succ) ∈ sixBalanced ∧ finitePairPoint i.succ 0=finitePairPoint i.succ 1 := by decide

def absorptionCase : Fin 5 → Fin 10 × Fin 26 × Fin 4 := ![(0,2,0),(2,9,2),(2,11,2),(8,21,0),(8,23,0)]

def absorptionChoice : Fin 5 → Fin 2 → Fin 3 × Fin 22 × Fin 22 := ![![(0,6,4),(0,18,16)],![(0,15,5),(0,15,5)],![(0,16,6),(0,16,6)],![(0,5,3),(0,17,15)],![(0,6,4),(0,18,16)]]

theorem core_coverage_cases : ∀ i e,pairSource e=corePair i → (∃ k,coreEdge i k=e) ∨ ∃ a : Fin 5,(absorptionCase a).1=i ∧ (absorptionCase a).2.1=e := by decide

theorem absorption_target : ∀ a,pairTarget (absorptionCase a).2.1=finitePair (absorptionCase a).2.2 := by decide

theorem absorption_arithmetic : ∀ a k,let e := (absorptionCase a).2.1; let i := (absorptionCase a).1; let t := absorptionChoice a k; let l := pairLabel (coreEdge i t.1);
  (pairLabel e+pairLabel e+pairLabel e)+integerM (finitePairPoint (absorptionCase a).2.2 k) = (l+l+l)+integerM (witnessNum t.2.1) ∧
  witnessNum t.2.1-(pairVector (pairTarget (coreEdge i t.1))+pairVector (pairTarget (coreEdge i t.1))+pairVector (pairTarget (coreEdge i t.1)))=witnessNum t.2.2 := by decide

def coreJoin : Fin 10 → Fin 2 → Fin 22 × Fin 22 × Fin 22 × Fin 22 := ![![(6,4,6,3),(6,3,5,3)],![(11,2,11,1),(16,7,15,7)],![(11,0,11,0),(11,0,11,0)],![(12,2,12,1),(18,7,17,7)],![(13,2,13,2),(13,2,13,2)],![(12,2,12,2),(12,2,12,2)],![(11,2,11,2),(11,2,11,2)],![(7,4,7,4),(7,4,7,4)],![(5,3,5,3),(5,3,5,3)],![(1,0,1,0),(1,0,1,0)]]

theorem coreJoin_arithmetic : ∀ i (k : Fin 2),let e := coreEdge i k.castSucc; let f := coreEdge i k.succ; let t := coreJoin i k;
 witnessNum t.1-(pairVector (pairTarget e)+pairVector (pairTarget e)+pairVector (pairTarget e))=witnessNum t.2.1 ∧
 witnessNum t.2.2.1-(pairVector (pairTarget f)+pairVector (pairTarget f)+pairVector (pairTarget f))=witnessNum t.2.2.2 ∧
 (pairLabel e+pairLabel e+pairLabel e)+integerM (witnessNum t.1)=(pairLabel f+pairLabel f+pairLabel f)+integerM (witnessNum t.2.2.1) := by decide

theorem pair_nonempty_witness : ∀ i : Fin 14,∃ a b : Fin 22,witnessNum a-(pairVector i+pairVector i+pairVector i)=witnessNum b := by decide

theorem finite_pair_witness : ∀ i k,∃ a b : Fin 22,finitePairPoint i k=witnessNum a ∧ finitePairPoint i k-(pairVector (finitePair i)+pairVector (finitePair i)+pairVector (finitePair i))=witnessNum b := by decide

theorem pair_singleton_children : ∀ e,pairSource e=1 → pairTarget e=5 ∧ ∃ k : Fin 2, (pairLabel e+pairLabel e+pairLabel e)+integerM (finitePairPoint 1 0)=finitePairPoint 0 k := by decide

end RauzyN4

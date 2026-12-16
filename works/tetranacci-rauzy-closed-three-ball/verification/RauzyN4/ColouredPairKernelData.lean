import RauzyN4.ColouredPairGeometry
import RauzyN4.RootLocalTopology

noncomputable section
open Set
namespace RauzyN4.Coloured.Kernel
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

abbrev StateId := Colour × Fin 37 × Colour
def carryVector : Fin 37 → Z4 := ![![-1,-1,1,1],![-1,0,0,0],![-1,0,0,1],![-1,0,1,-1],![-1,0,1,0],![-1,1,-1,0],![-1,1,-1,1],![-1,1,0,-1],![-1,1,0,0],![-1,1,1,-1],![0,-1,0,0],![0,-1,0,1],![0,-1,1,-1],![0,-1,1,0],![0,-1,1,1],![0,0,-1,0],![0,0,-1,1],![0,0,0,-1],![0,0,0,0],![0,0,0,1],![0,0,1,-1],![0,0,1,0],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,0,-1],![0,1,0,0],![1,-1,-1,1],![1,-1,0,0],![1,-1,0,1],![1,-1,1,-1],![1,-1,1,0],![1,0,-1,0],![1,0,-1,1],![1,0,0,-1],![1,0,0,0],![1,1,-1,-1]]
theorem carryVector_range : Finset.univ.image carryVector=binaryCarries := by decide
theorem carryVector_mem : ∀ k,carryVector k ∈ binaryCarries := by decide
def carryIndex (q : Z4) : Fin 37 := if q=![-1,-1,1,1] then 0 else if q=![-1,0,0,0] then 1 else if q=![-1,0,0,1] then 2 else if q=![-1,0,1,-1] then 3 else if q=![-1,0,1,0] then 4 else if q=![-1,1,-1,0] then 5 else if q=![-1,1,-1,1] then 6 else if q=![-1,1,0,-1] then 7 else if q=![-1,1,0,0] then 8 else if q=![-1,1,1,-1] then 9 else if q=![0,-1,0,0] then 10 else if q=![0,-1,0,1] then 11 else if q=![0,-1,1,-1] then 12 else if q=![0,-1,1,0] then 13 else if q=![0,-1,1,1] then 14 else if q=![0,0,-1,0] then 15 else if q=![0,0,-1,1] then 16 else if q=![0,0,0,-1] then 17 else if q=![0,0,0,0] then 18 else if q=![0,0,0,1] then 19 else if q=![0,0,1,-1] then 20 else if q=![0,0,1,0] then 21 else if q=![0,1,-1,-1] then 22 else if q=![0,1,-1,0] then 23 else if q=![0,1,-1,1] then 24 else if q=![0,1,0,-1] then 25 else if q=![0,1,0,0] then 26 else if q=![1,-1,-1,1] then 27 else if q=![1,-1,0,0] then 28 else if q=![1,-1,0,1] then 29 else if q=![1,-1,1,-1] then 30 else if q=![1,-1,1,0] then 31 else if q=![1,0,-1,0] then 32 else if q=![1,0,-1,1] then 33 else if q=![1,0,0,-1] then 34 else if q=![1,0,0,0] then 35 else 36
theorem carryIndex_left_inverse : ∀ k : Fin 37,carryIndex (carryVector k)=k := by intro k; fin_cases k <;> decide
theorem carryIndex_spec {q : Z4} (hq : q ∈ binaryCarries) : carryVector (carryIndex q)=q := by
  rw [← carryVector_range] at hq
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq
  rw [carryIndex_left_inverse]
def state (s : StateId) : PairState := (s.1,carryVector s.2.1,s.2.2)
def rankData : Colour → Fin 37 → Colour → ℕ := ![![![1,2,0,3],![0,0,0,0],![1,0,0,0],![0,0,0,3],![1,0,0,0],![1,0,2,2],![1,0,2,2],![1,0,2,2],![1,0,2,2],![1,0,2,2],![0,1,1,1],![0,1,1,1],![0,1,1,1],![0,1,1,1],![0,1,1,1],![0,1,1,1],![0,0,3,0],![0,1,1,1],![0,0,0,0],![0,0,0,0],![0,0,0,3],![0,0,0,0],![0,1,1,1],![0,0,2,2],![0,0,2,2],![0,0,0,4],![0,0,0,0],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![0,1,1,1],![1,1,1,1],![0,1,1,1],![1,1,1,1]],![![1,1,1,1],![1,0,2,2],![1,1,1,1],![1,0,2,2],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![0,2,0,0],![0,2,0,0],![0,2,0,3],![0,2,0,3],![1,2,0,3],![0,0,2,2],![0,0,2,2],![0,0,0,4],![0,0,0,0],![1,0,0,0],![0,0,0,3],![1,0,0,0],![1,2,2,2],![1,2,2,2],![1,2,2,2],![1,2,2,2],![1,2,2,2],![0,1,1,1],![0,1,1,1],![0,1,1,1],![0,1,1,1],![0,1,1,1],![0,1,1,1],![0,0,2,2],![0,1,1,1],![0,0,0,0],![2,1,1,1]],![![1,1,1,1],![1,0,0,0],![1,1,1,1],![1,2,3,3],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![0,2,2,2],![0,2,2,2],![2,2,2,2],![2,2,2,2],![1,2,2,2],![0,0,3,0],![0,0,3,0],![0,0,0,3],![0,0,0,0],![1,0,0,0],![3,2,3,3],![1,2,3,3],![1,0,2,2],![1,0,2,2],![1,0,2,2],![1,0,2,2],![1,0,2,2],![2,1,1,1],![2,1,1,1],![2,1,1,1],![2,1,1,1],![2,1,1,1],![0,1,1,1],![0,2,3,0],![0,1,1,1],![0,2,0,0],![0,1,1,1]],![![1,1,1,1],![1,0,0,0],![1,1,1,1],![1,2,0,3],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![1,1,1,1],![0,2,2,2],![4,2,2,2],![2,2,2,2],![2,2,2,2],![1,2,2,2],![0,0,3,3],![3,3,3,3],![0,0,0,4],![0,0,0,0],![1,4,3,4],![0,2,0,3],![1,2,0,3],![1,3,2,2],![1,3,2,2],![1,3,2,2],![1,0,2,2],![1,0,2,2],![2,1,1,1],![2,1,1,1],![2,1,1,1],![2,1,1,1],![2,1,1,1],![0,1,1,1],![3,2,3,3],![0,1,1,1],![0,2,0,0],![3,1,1,1]]]
def rank (s : StateId) : ℕ := rankData s.1 s.2.1 s.2.2
def successor (s : StateId) (a b : Fin 7) : StateId := (edgeTarget a,carryIndex (pairChild (state s) a b).2.1,edgeTarget b)
theorem successor_spec (s : StateId) (a b : Fin 7) (h : (pairChild (state s) a b).2.1 ∈ binaryCarries) :
    state (successor s a b)=pairChild (state s) a b := by
  exact congrArg (fun q : Z4 => (edgeTarget a,q,edgeTarget b)) (carryIndex_spec h)
def liveId : Fin 162 → StateId := ![(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,4,1),(0,4,2),(0,4,3),(0,5,1),(0,6,1),(0,7,1),(0,8,1),(0,9,1),(0,10,0),(0,11,0),(0,12,0),(0,13,0),(0,14,0),(0,15,0),(0,16,0),(0,16,1),(0,16,3),(0,17,0),(0,18,0),(0,18,1),(0,18,2),(0,18,3),(0,19,0),(0,19,1),(0,19,2),(0,19,3),(0,20,0),(0,20,1),(0,20,2),(0,21,0),(0,21,1),(0,21,2),(0,21,3),(0,22,0),(0,23,0),(0,23,1),(0,24,0),(0,24,1),(0,25,0),(0,25,1),(0,25,2),(0,26,0),(0,26,1),(0,26,2),(0,26,3),(0,33,0),(0,35,0),(1,1,1),(1,3,1),(1,10,0),(1,10,2),(1,10,3),(1,11,0),(1,11,2),(1,11,3),(1,12,0),(1,12,2),(1,13,0),(1,13,2),(1,14,2),(1,15,0),(1,15,1),(1,16,0),(1,16,1),(1,17,0),(1,17,1),(1,17,2),(1,18,0),(1,18,1),(1,18,2),(1,18,3),(1,19,1),(1,19,2),(1,19,3),(1,20,0),(1,20,1),(1,20,2),(1,21,1),(1,21,2),(1,21,3),(1,27,0),(1,28,0),(1,29,0),(1,30,0),(1,31,0),(1,32,0),(1,33,0),(1,33,1),(1,34,0),(1,35,0),(1,35,1),(1,35,2),(1,35,3),(2,1,1),(2,1,2),(2,1,3),(2,10,0),(2,11,0),(2,15,0),(2,15,1),(2,15,3),(2,16,0),(2,16,1),(2,16,3),(2,17,0),(2,17,1),(2,17,2),(2,18,0),(2,18,1),(2,18,2),(2,18,3),(2,19,1),(2,19,2),(2,19,3),(2,22,1),(2,23,1),(2,24,1),(2,25,1),(2,26,1),(2,32,0),(2,33,0),(2,33,3),(2,34,0),(2,35,0),(2,35,2),(2,35,3),(2,36,0),(3,1,1),(3,1,2),(3,1,3),(3,3,2),(3,10,0),(3,15,0),(3,15,1),(3,17,0),(3,17,1),(3,17,2),(3,18,0),(3,18,1),(3,18,2),(3,18,3),(3,20,0),(3,20,2),(3,21,2),(3,25,1),(3,26,1),(3,32,0),(3,34,0),(3,35,0),(3,35,2),(3,35,3)]
def liveIndexData : Colour → Fin 37 → Colour → Fin 162 := ![![![0,0,0,0],![1,2,3,4],![0,5,6,7],![8,9,10,0],![0,11,12,13],![0,14,0,0],![0,15,0,0],![0,16,0,0],![0,17,0,0],![0,18,0,0],![19,0,0,0],![20,0,0,0],![21,0,0,0],![22,0,0,0],![23,0,0,0],![24,0,0,0],![25,26,0,27],![28,0,0,0],![29,30,31,32],![33,34,35,36],![37,38,39,0],![40,41,42,43],![44,0,0,0],![45,46,0,0],![47,48,0,0],![49,50,51,0],![52,53,54,55],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![56,0,0,0],![0,0,0,0],![57,0,0,0],![0,0,0,0]],![![0,0,0,0],![0,58,0,0],![0,0,0,0],![0,59,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![60,0,61,62],![63,0,64,65],![66,0,67,0],![68,0,69,0],![0,0,70,0],![71,72,0,0],![73,74,0,0],![75,76,77,0],![78,79,80,81],![0,82,83,84],![85,86,87,0],![0,88,89,90],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![91,0,0,0],![92,0,0,0],![93,0,0,0],![94,0,0,0],![95,0,0,0],![96,0,0,0],![97,98,0,0],![99,0,0,0],![100,101,102,103],![0,0,0,0]],![![0,0,0,0],![0,104,105,106],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![107,0,0,0],![108,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![109,110,0,111],![112,113,0,114],![115,116,117,0],![118,119,120,121],![0,122,123,124],![0,0,0,0],![0,0,0,0],![0,125,0,0],![0,126,0,0],![0,127,0,0],![0,128,0,0],![0,129,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![130,0,0,0],![131,0,0,132],![133,0,0,0],![134,0,135,136],![137,0,0,0]],![![0,0,0,0],![0,138,139,140],![0,0,0,0],![0,0,141,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![142,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![143,144,0,0],![0,0,0,0],![145,146,147,0],![148,149,150,151],![0,0,0,0],![152,0,153,0],![0,0,154,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,155,0,0],![0,156,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![0,0,0,0],![157,0,0,0],![0,0,0,0],![158,0,0,0],![159,0,160,161],![0,0,0,0]]]
def liveIndex (s : StateId) : Fin 162 := liveIndexData s.1 s.2.1 s.2.2
theorem live_rank_zero : ∀ k : Fin 162,rank (liveId k)=0 := by intro k; fin_cases k <;> rfl
theorem liveIndex_spec : ∀ s : StateId,rank s=0 → liveId (liveIndex s)=s := by rintro ⟨i,k,j⟩; fin_cases i <;> fin_cases k <;> fin_cases j <;> decide
theorem rank_zero_iff_live (s : StateId) : rank s=0 ↔ ∃ k : Fin 162,liveId k=s := by
  constructor
  · intro h; exact ⟨liveIndex s,liveIndex_spec s h⟩
  · rintro ⟨k,rfl⟩; exact live_rank_zero k
private theorem rank_check_0_0 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,0,j) → PairCompatible (state (0,0,j)) a b →
  (pairChild (state (0,0,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,0,j) a b) ∧ rank (successor (0,0,j) a b)<rank (0,0,j) := by decide
private theorem rank_check_0_1 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,1,j) → PairCompatible (state (0,1,j)) a b →
  (pairChild (state (0,1,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,1,j) a b) ∧ rank (successor (0,1,j) a b)<rank (0,1,j) := by decide
private theorem rank_check_0_2 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,2,j) → PairCompatible (state (0,2,j)) a b →
  (pairChild (state (0,2,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,2,j) a b) ∧ rank (successor (0,2,j) a b)<rank (0,2,j) := by decide
private theorem rank_check_0_3 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,3,j) → PairCompatible (state (0,3,j)) a b →
  (pairChild (state (0,3,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,3,j) a b) ∧ rank (successor (0,3,j) a b)<rank (0,3,j) := by decide
private theorem rank_check_0_4 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,4,j) → PairCompatible (state (0,4,j)) a b →
  (pairChild (state (0,4,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,4,j) a b) ∧ rank (successor (0,4,j) a b)<rank (0,4,j) := by decide
private theorem rank_check_0_5 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,5,j) → PairCompatible (state (0,5,j)) a b →
  (pairChild (state (0,5,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,5,j) a b) ∧ rank (successor (0,5,j) a b)<rank (0,5,j) := by decide
private theorem rank_check_0_6 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,6,j) → PairCompatible (state (0,6,j)) a b →
  (pairChild (state (0,6,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,6,j) a b) ∧ rank (successor (0,6,j) a b)<rank (0,6,j) := by decide
private theorem rank_check_0_7 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,7,j) → PairCompatible (state (0,7,j)) a b →
  (pairChild (state (0,7,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,7,j) a b) ∧ rank (successor (0,7,j) a b)<rank (0,7,j) := by decide
private theorem rank_check_0_8 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,8,j) → PairCompatible (state (0,8,j)) a b →
  (pairChild (state (0,8,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,8,j) a b) ∧ rank (successor (0,8,j) a b)<rank (0,8,j) := by decide
private theorem rank_check_0_9 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,9,j) → PairCompatible (state (0,9,j)) a b →
  (pairChild (state (0,9,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,9,j) a b) ∧ rank (successor (0,9,j) a b)<rank (0,9,j) := by decide
private theorem rank_check_0_10 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,10,j) → PairCompatible (state (0,10,j)) a b →
  (pairChild (state (0,10,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,10,j) a b) ∧ rank (successor (0,10,j) a b)<rank (0,10,j) := by decide
private theorem rank_check_0_11 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,11,j) → PairCompatible (state (0,11,j)) a b →
  (pairChild (state (0,11,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,11,j) a b) ∧ rank (successor (0,11,j) a b)<rank (0,11,j) := by decide
private theorem rank_check_0_12 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,12,j) → PairCompatible (state (0,12,j)) a b →
  (pairChild (state (0,12,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,12,j) a b) ∧ rank (successor (0,12,j) a b)<rank (0,12,j) := by decide
private theorem rank_check_0_13 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,13,j) → PairCompatible (state (0,13,j)) a b →
  (pairChild (state (0,13,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,13,j) a b) ∧ rank (successor (0,13,j) a b)<rank (0,13,j) := by decide
private theorem rank_check_0_14 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,14,j) → PairCompatible (state (0,14,j)) a b →
  (pairChild (state (0,14,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,14,j) a b) ∧ rank (successor (0,14,j) a b)<rank (0,14,j) := by decide
private theorem rank_check_0_15 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,15,j) → PairCompatible (state (0,15,j)) a b →
  (pairChild (state (0,15,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,15,j) a b) ∧ rank (successor (0,15,j) a b)<rank (0,15,j) := by decide
private theorem rank_check_0_16 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,16,j) → PairCompatible (state (0,16,j)) a b →
  (pairChild (state (0,16,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,16,j) a b) ∧ rank (successor (0,16,j) a b)<rank (0,16,j) := by decide
private theorem rank_check_0_17 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,17,j) → PairCompatible (state (0,17,j)) a b →
  (pairChild (state (0,17,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,17,j) a b) ∧ rank (successor (0,17,j) a b)<rank (0,17,j) := by decide
private theorem rank_check_0_18 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,18,j) → PairCompatible (state (0,18,j)) a b →
  (pairChild (state (0,18,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,18,j) a b) ∧ rank (successor (0,18,j) a b)<rank (0,18,j) := by decide
private theorem rank_check_0_19 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,19,j) → PairCompatible (state (0,19,j)) a b →
  (pairChild (state (0,19,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,19,j) a b) ∧ rank (successor (0,19,j) a b)<rank (0,19,j) := by decide
private theorem rank_check_0_20 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,20,j) → PairCompatible (state (0,20,j)) a b →
  (pairChild (state (0,20,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,20,j) a b) ∧ rank (successor (0,20,j) a b)<rank (0,20,j) := by decide
private theorem rank_check_0_21 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,21,j) → PairCompatible (state (0,21,j)) a b →
  (pairChild (state (0,21,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,21,j) a b) ∧ rank (successor (0,21,j) a b)<rank (0,21,j) := by decide
private theorem rank_check_0_22 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,22,j) → PairCompatible (state (0,22,j)) a b →
  (pairChild (state (0,22,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,22,j) a b) ∧ rank (successor (0,22,j) a b)<rank (0,22,j) := by decide
private theorem rank_check_0_23 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,23,j) → PairCompatible (state (0,23,j)) a b →
  (pairChild (state (0,23,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,23,j) a b) ∧ rank (successor (0,23,j) a b)<rank (0,23,j) := by decide
private theorem rank_check_0_24 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,24,j) → PairCompatible (state (0,24,j)) a b →
  (pairChild (state (0,24,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,24,j) a b) ∧ rank (successor (0,24,j) a b)<rank (0,24,j) := by decide
private theorem rank_check_0_25 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,25,j) → PairCompatible (state (0,25,j)) a b →
  (pairChild (state (0,25,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,25,j) a b) ∧ rank (successor (0,25,j) a b)<rank (0,25,j) := by decide
private theorem rank_check_0_26 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,26,j) → PairCompatible (state (0,26,j)) a b →
  (pairChild (state (0,26,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,26,j) a b) ∧ rank (successor (0,26,j) a b)<rank (0,26,j) := by decide
private theorem rank_check_0_27 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,27,j) → PairCompatible (state (0,27,j)) a b →
  (pairChild (state (0,27,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,27,j) a b) ∧ rank (successor (0,27,j) a b)<rank (0,27,j) := by decide
private theorem rank_check_0_28 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,28,j) → PairCompatible (state (0,28,j)) a b →
  (pairChild (state (0,28,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,28,j) a b) ∧ rank (successor (0,28,j) a b)<rank (0,28,j) := by decide
private theorem rank_check_0_29 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,29,j) → PairCompatible (state (0,29,j)) a b →
  (pairChild (state (0,29,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,29,j) a b) ∧ rank (successor (0,29,j) a b)<rank (0,29,j) := by decide
private theorem rank_check_0_30 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,30,j) → PairCompatible (state (0,30,j)) a b →
  (pairChild (state (0,30,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,30,j) a b) ∧ rank (successor (0,30,j) a b)<rank (0,30,j) := by decide
private theorem rank_check_0_31 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,31,j) → PairCompatible (state (0,31,j)) a b →
  (pairChild (state (0,31,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,31,j) a b) ∧ rank (successor (0,31,j) a b)<rank (0,31,j) := by decide
private theorem rank_check_0_32 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,32,j) → PairCompatible (state (0,32,j)) a b →
  (pairChild (state (0,32,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,32,j) a b) ∧ rank (successor (0,32,j) a b)<rank (0,32,j) := by decide
private theorem rank_check_0_33 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,33,j) → PairCompatible (state (0,33,j)) a b →
  (pairChild (state (0,33,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,33,j) a b) ∧ rank (successor (0,33,j) a b)<rank (0,33,j) := by decide
private theorem rank_check_0_34 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,34,j) → PairCompatible (state (0,34,j)) a b →
  (pairChild (state (0,34,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,34,j) a b) ∧ rank (successor (0,34,j) a b)<rank (0,34,j) := by decide
private theorem rank_check_0_35 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,35,j) → PairCompatible (state (0,35,j)) a b →
  (pairChild (state (0,35,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,35,j) a b) ∧ rank (successor (0,35,j) a b)<rank (0,35,j) := by decide
private theorem rank_check_0_36 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (0,36,j) → PairCompatible (state (0,36,j)) a b →
  (pairChild (state (0,36,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (0,36,j) a b) ∧ rank (successor (0,36,j) a b)<rank (0,36,j) := by decide
private theorem rank_check_1_0 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,0,j) → PairCompatible (state (1,0,j)) a b →
  (pairChild (state (1,0,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,0,j) a b) ∧ rank (successor (1,0,j) a b)<rank (1,0,j) := by decide
private theorem rank_check_1_1 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,1,j) → PairCompatible (state (1,1,j)) a b →
  (pairChild (state (1,1,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,1,j) a b) ∧ rank (successor (1,1,j) a b)<rank (1,1,j) := by decide
private theorem rank_check_1_2 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,2,j) → PairCompatible (state (1,2,j)) a b →
  (pairChild (state (1,2,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,2,j) a b) ∧ rank (successor (1,2,j) a b)<rank (1,2,j) := by decide
private theorem rank_check_1_3 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,3,j) → PairCompatible (state (1,3,j)) a b →
  (pairChild (state (1,3,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,3,j) a b) ∧ rank (successor (1,3,j) a b)<rank (1,3,j) := by decide
private theorem rank_check_1_4 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,4,j) → PairCompatible (state (1,4,j)) a b →
  (pairChild (state (1,4,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,4,j) a b) ∧ rank (successor (1,4,j) a b)<rank (1,4,j) := by decide
private theorem rank_check_1_5 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,5,j) → PairCompatible (state (1,5,j)) a b →
  (pairChild (state (1,5,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,5,j) a b) ∧ rank (successor (1,5,j) a b)<rank (1,5,j) := by decide
private theorem rank_check_1_6 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,6,j) → PairCompatible (state (1,6,j)) a b →
  (pairChild (state (1,6,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,6,j) a b) ∧ rank (successor (1,6,j) a b)<rank (1,6,j) := by decide
private theorem rank_check_1_7 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,7,j) → PairCompatible (state (1,7,j)) a b →
  (pairChild (state (1,7,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,7,j) a b) ∧ rank (successor (1,7,j) a b)<rank (1,7,j) := by decide
private theorem rank_check_1_8 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,8,j) → PairCompatible (state (1,8,j)) a b →
  (pairChild (state (1,8,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,8,j) a b) ∧ rank (successor (1,8,j) a b)<rank (1,8,j) := by decide
private theorem rank_check_1_9 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,9,j) → PairCompatible (state (1,9,j)) a b →
  (pairChild (state (1,9,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,9,j) a b) ∧ rank (successor (1,9,j) a b)<rank (1,9,j) := by decide
private theorem rank_check_1_10 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,10,j) → PairCompatible (state (1,10,j)) a b →
  (pairChild (state (1,10,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,10,j) a b) ∧ rank (successor (1,10,j) a b)<rank (1,10,j) := by decide
private theorem rank_check_1_11 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,11,j) → PairCompatible (state (1,11,j)) a b →
  (pairChild (state (1,11,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,11,j) a b) ∧ rank (successor (1,11,j) a b)<rank (1,11,j) := by decide
private theorem rank_check_1_12 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,12,j) → PairCompatible (state (1,12,j)) a b →
  (pairChild (state (1,12,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,12,j) a b) ∧ rank (successor (1,12,j) a b)<rank (1,12,j) := by decide
private theorem rank_check_1_13 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,13,j) → PairCompatible (state (1,13,j)) a b →
  (pairChild (state (1,13,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,13,j) a b) ∧ rank (successor (1,13,j) a b)<rank (1,13,j) := by decide
private theorem rank_check_1_14 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,14,j) → PairCompatible (state (1,14,j)) a b →
  (pairChild (state (1,14,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,14,j) a b) ∧ rank (successor (1,14,j) a b)<rank (1,14,j) := by decide
private theorem rank_check_1_15 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,15,j) → PairCompatible (state (1,15,j)) a b →
  (pairChild (state (1,15,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,15,j) a b) ∧ rank (successor (1,15,j) a b)<rank (1,15,j) := by decide
private theorem rank_check_1_16 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,16,j) → PairCompatible (state (1,16,j)) a b →
  (pairChild (state (1,16,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,16,j) a b) ∧ rank (successor (1,16,j) a b)<rank (1,16,j) := by decide
private theorem rank_check_1_17 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,17,j) → PairCompatible (state (1,17,j)) a b →
  (pairChild (state (1,17,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,17,j) a b) ∧ rank (successor (1,17,j) a b)<rank (1,17,j) := by decide
private theorem rank_check_1_18 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,18,j) → PairCompatible (state (1,18,j)) a b →
  (pairChild (state (1,18,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,18,j) a b) ∧ rank (successor (1,18,j) a b)<rank (1,18,j) := by decide
private theorem rank_check_1_19 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,19,j) → PairCompatible (state (1,19,j)) a b →
  (pairChild (state (1,19,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,19,j) a b) ∧ rank (successor (1,19,j) a b)<rank (1,19,j) := by decide
private theorem rank_check_1_20 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,20,j) → PairCompatible (state (1,20,j)) a b →
  (pairChild (state (1,20,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,20,j) a b) ∧ rank (successor (1,20,j) a b)<rank (1,20,j) := by decide
private theorem rank_check_1_21 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,21,j) → PairCompatible (state (1,21,j)) a b →
  (pairChild (state (1,21,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,21,j) a b) ∧ rank (successor (1,21,j) a b)<rank (1,21,j) := by decide
private theorem rank_check_1_22 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,22,j) → PairCompatible (state (1,22,j)) a b →
  (pairChild (state (1,22,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,22,j) a b) ∧ rank (successor (1,22,j) a b)<rank (1,22,j) := by decide
private theorem rank_check_1_23 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,23,j) → PairCompatible (state (1,23,j)) a b →
  (pairChild (state (1,23,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,23,j) a b) ∧ rank (successor (1,23,j) a b)<rank (1,23,j) := by decide
private theorem rank_check_1_24 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,24,j) → PairCompatible (state (1,24,j)) a b →
  (pairChild (state (1,24,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,24,j) a b) ∧ rank (successor (1,24,j) a b)<rank (1,24,j) := by decide
private theorem rank_check_1_25 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,25,j) → PairCompatible (state (1,25,j)) a b →
  (pairChild (state (1,25,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,25,j) a b) ∧ rank (successor (1,25,j) a b)<rank (1,25,j) := by decide
private theorem rank_check_1_26 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,26,j) → PairCompatible (state (1,26,j)) a b →
  (pairChild (state (1,26,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,26,j) a b) ∧ rank (successor (1,26,j) a b)<rank (1,26,j) := by decide
private theorem rank_check_1_27 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,27,j) → PairCompatible (state (1,27,j)) a b →
  (pairChild (state (1,27,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,27,j) a b) ∧ rank (successor (1,27,j) a b)<rank (1,27,j) := by decide
private theorem rank_check_1_28 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,28,j) → PairCompatible (state (1,28,j)) a b →
  (pairChild (state (1,28,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,28,j) a b) ∧ rank (successor (1,28,j) a b)<rank (1,28,j) := by decide
private theorem rank_check_1_29 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,29,j) → PairCompatible (state (1,29,j)) a b →
  (pairChild (state (1,29,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,29,j) a b) ∧ rank (successor (1,29,j) a b)<rank (1,29,j) := by decide
private theorem rank_check_1_30 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,30,j) → PairCompatible (state (1,30,j)) a b →
  (pairChild (state (1,30,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,30,j) a b) ∧ rank (successor (1,30,j) a b)<rank (1,30,j) := by decide
private theorem rank_check_1_31 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,31,j) → PairCompatible (state (1,31,j)) a b →
  (pairChild (state (1,31,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,31,j) a b) ∧ rank (successor (1,31,j) a b)<rank (1,31,j) := by decide
private theorem rank_check_1_32 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,32,j) → PairCompatible (state (1,32,j)) a b →
  (pairChild (state (1,32,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,32,j) a b) ∧ rank (successor (1,32,j) a b)<rank (1,32,j) := by decide
private theorem rank_check_1_33 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,33,j) → PairCompatible (state (1,33,j)) a b →
  (pairChild (state (1,33,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,33,j) a b) ∧ rank (successor (1,33,j) a b)<rank (1,33,j) := by decide
private theorem rank_check_1_34 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,34,j) → PairCompatible (state (1,34,j)) a b →
  (pairChild (state (1,34,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,34,j) a b) ∧ rank (successor (1,34,j) a b)<rank (1,34,j) := by decide
private theorem rank_check_1_35 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,35,j) → PairCompatible (state (1,35,j)) a b →
  (pairChild (state (1,35,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,35,j) a b) ∧ rank (successor (1,35,j) a b)<rank (1,35,j) := by decide
private theorem rank_check_1_36 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (1,36,j) → PairCompatible (state (1,36,j)) a b →
  (pairChild (state (1,36,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (1,36,j) a b) ∧ rank (successor (1,36,j) a b)<rank (1,36,j) := by decide
private theorem rank_check_2_0 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,0,j) → PairCompatible (state (2,0,j)) a b →
  (pairChild (state (2,0,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,0,j) a b) ∧ rank (successor (2,0,j) a b)<rank (2,0,j) := by decide
private theorem rank_check_2_1 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,1,j) → PairCompatible (state (2,1,j)) a b →
  (pairChild (state (2,1,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,1,j) a b) ∧ rank (successor (2,1,j) a b)<rank (2,1,j) := by decide
private theorem rank_check_2_2 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,2,j) → PairCompatible (state (2,2,j)) a b →
  (pairChild (state (2,2,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,2,j) a b) ∧ rank (successor (2,2,j) a b)<rank (2,2,j) := by decide
private theorem rank_check_2_3 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,3,j) → PairCompatible (state (2,3,j)) a b →
  (pairChild (state (2,3,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,3,j) a b) ∧ rank (successor (2,3,j) a b)<rank (2,3,j) := by decide
private theorem rank_check_2_4 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,4,j) → PairCompatible (state (2,4,j)) a b →
  (pairChild (state (2,4,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,4,j) a b) ∧ rank (successor (2,4,j) a b)<rank (2,4,j) := by decide
private theorem rank_check_2_5 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,5,j) → PairCompatible (state (2,5,j)) a b →
  (pairChild (state (2,5,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,5,j) a b) ∧ rank (successor (2,5,j) a b)<rank (2,5,j) := by decide
private theorem rank_check_2_6 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,6,j) → PairCompatible (state (2,6,j)) a b →
  (pairChild (state (2,6,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,6,j) a b) ∧ rank (successor (2,6,j) a b)<rank (2,6,j) := by decide
private theorem rank_check_2_7 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,7,j) → PairCompatible (state (2,7,j)) a b →
  (pairChild (state (2,7,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,7,j) a b) ∧ rank (successor (2,7,j) a b)<rank (2,7,j) := by decide
private theorem rank_check_2_8 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,8,j) → PairCompatible (state (2,8,j)) a b →
  (pairChild (state (2,8,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,8,j) a b) ∧ rank (successor (2,8,j) a b)<rank (2,8,j) := by decide
private theorem rank_check_2_9 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,9,j) → PairCompatible (state (2,9,j)) a b →
  (pairChild (state (2,9,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,9,j) a b) ∧ rank (successor (2,9,j) a b)<rank (2,9,j) := by decide
private theorem rank_check_2_10 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,10,j) → PairCompatible (state (2,10,j)) a b →
  (pairChild (state (2,10,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,10,j) a b) ∧ rank (successor (2,10,j) a b)<rank (2,10,j) := by decide
private theorem rank_check_2_11 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,11,j) → PairCompatible (state (2,11,j)) a b →
  (pairChild (state (2,11,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,11,j) a b) ∧ rank (successor (2,11,j) a b)<rank (2,11,j) := by decide
private theorem rank_check_2_12 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,12,j) → PairCompatible (state (2,12,j)) a b →
  (pairChild (state (2,12,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,12,j) a b) ∧ rank (successor (2,12,j) a b)<rank (2,12,j) := by decide
private theorem rank_check_2_13 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,13,j) → PairCompatible (state (2,13,j)) a b →
  (pairChild (state (2,13,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,13,j) a b) ∧ rank (successor (2,13,j) a b)<rank (2,13,j) := by decide
private theorem rank_check_2_14 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,14,j) → PairCompatible (state (2,14,j)) a b →
  (pairChild (state (2,14,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,14,j) a b) ∧ rank (successor (2,14,j) a b)<rank (2,14,j) := by decide
private theorem rank_check_2_15 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,15,j) → PairCompatible (state (2,15,j)) a b →
  (pairChild (state (2,15,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,15,j) a b) ∧ rank (successor (2,15,j) a b)<rank (2,15,j) := by decide
private theorem rank_check_2_16 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,16,j) → PairCompatible (state (2,16,j)) a b →
  (pairChild (state (2,16,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,16,j) a b) ∧ rank (successor (2,16,j) a b)<rank (2,16,j) := by decide
private theorem rank_check_2_17 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,17,j) → PairCompatible (state (2,17,j)) a b →
  (pairChild (state (2,17,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,17,j) a b) ∧ rank (successor (2,17,j) a b)<rank (2,17,j) := by decide
private theorem rank_check_2_18 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,18,j) → PairCompatible (state (2,18,j)) a b →
  (pairChild (state (2,18,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,18,j) a b) ∧ rank (successor (2,18,j) a b)<rank (2,18,j) := by decide
private theorem rank_check_2_19 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,19,j) → PairCompatible (state (2,19,j)) a b →
  (pairChild (state (2,19,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,19,j) a b) ∧ rank (successor (2,19,j) a b)<rank (2,19,j) := by decide
private theorem rank_check_2_20 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,20,j) → PairCompatible (state (2,20,j)) a b →
  (pairChild (state (2,20,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,20,j) a b) ∧ rank (successor (2,20,j) a b)<rank (2,20,j) := by decide
private theorem rank_check_2_21 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,21,j) → PairCompatible (state (2,21,j)) a b →
  (pairChild (state (2,21,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,21,j) a b) ∧ rank (successor (2,21,j) a b)<rank (2,21,j) := by decide
private theorem rank_check_2_22 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,22,j) → PairCompatible (state (2,22,j)) a b →
  (pairChild (state (2,22,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,22,j) a b) ∧ rank (successor (2,22,j) a b)<rank (2,22,j) := by decide
private theorem rank_check_2_23 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,23,j) → PairCompatible (state (2,23,j)) a b →
  (pairChild (state (2,23,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,23,j) a b) ∧ rank (successor (2,23,j) a b)<rank (2,23,j) := by decide
private theorem rank_check_2_24 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,24,j) → PairCompatible (state (2,24,j)) a b →
  (pairChild (state (2,24,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,24,j) a b) ∧ rank (successor (2,24,j) a b)<rank (2,24,j) := by decide
private theorem rank_check_2_25 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,25,j) → PairCompatible (state (2,25,j)) a b →
  (pairChild (state (2,25,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,25,j) a b) ∧ rank (successor (2,25,j) a b)<rank (2,25,j) := by decide
private theorem rank_check_2_26 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,26,j) → PairCompatible (state (2,26,j)) a b →
  (pairChild (state (2,26,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,26,j) a b) ∧ rank (successor (2,26,j) a b)<rank (2,26,j) := by decide
private theorem rank_check_2_27 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,27,j) → PairCompatible (state (2,27,j)) a b →
  (pairChild (state (2,27,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,27,j) a b) ∧ rank (successor (2,27,j) a b)<rank (2,27,j) := by decide
private theorem rank_check_2_28 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,28,j) → PairCompatible (state (2,28,j)) a b →
  (pairChild (state (2,28,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,28,j) a b) ∧ rank (successor (2,28,j) a b)<rank (2,28,j) := by decide
private theorem rank_check_2_29 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,29,j) → PairCompatible (state (2,29,j)) a b →
  (pairChild (state (2,29,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,29,j) a b) ∧ rank (successor (2,29,j) a b)<rank (2,29,j) := by decide
private theorem rank_check_2_30 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,30,j) → PairCompatible (state (2,30,j)) a b →
  (pairChild (state (2,30,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,30,j) a b) ∧ rank (successor (2,30,j) a b)<rank (2,30,j) := by decide
private theorem rank_check_2_31 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,31,j) → PairCompatible (state (2,31,j)) a b →
  (pairChild (state (2,31,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,31,j) a b) ∧ rank (successor (2,31,j) a b)<rank (2,31,j) := by decide
private theorem rank_check_2_32 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,32,j) → PairCompatible (state (2,32,j)) a b →
  (pairChild (state (2,32,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,32,j) a b) ∧ rank (successor (2,32,j) a b)<rank (2,32,j) := by decide
private theorem rank_check_2_33 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,33,j) → PairCompatible (state (2,33,j)) a b →
  (pairChild (state (2,33,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,33,j) a b) ∧ rank (successor (2,33,j) a b)<rank (2,33,j) := by decide
private theorem rank_check_2_34 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,34,j) → PairCompatible (state (2,34,j)) a b →
  (pairChild (state (2,34,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,34,j) a b) ∧ rank (successor (2,34,j) a b)<rank (2,34,j) := by decide
private theorem rank_check_2_35 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,35,j) → PairCompatible (state (2,35,j)) a b →
  (pairChild (state (2,35,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,35,j) a b) ∧ rank (successor (2,35,j) a b)<rank (2,35,j) := by decide
private theorem rank_check_2_36 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (2,36,j) → PairCompatible (state (2,36,j)) a b →
  (pairChild (state (2,36,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (2,36,j) a b) ∧ rank (successor (2,36,j) a b)<rank (2,36,j) := by decide
private theorem rank_check_3_0 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,0,j) → PairCompatible (state (3,0,j)) a b →
  (pairChild (state (3,0,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,0,j) a b) ∧ rank (successor (3,0,j) a b)<rank (3,0,j) := by decide
private theorem rank_check_3_1 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,1,j) → PairCompatible (state (3,1,j)) a b →
  (pairChild (state (3,1,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,1,j) a b) ∧ rank (successor (3,1,j) a b)<rank (3,1,j) := by decide
private theorem rank_check_3_2 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,2,j) → PairCompatible (state (3,2,j)) a b →
  (pairChild (state (3,2,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,2,j) a b) ∧ rank (successor (3,2,j) a b)<rank (3,2,j) := by decide
private theorem rank_check_3_3 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,3,j) → PairCompatible (state (3,3,j)) a b →
  (pairChild (state (3,3,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,3,j) a b) ∧ rank (successor (3,3,j) a b)<rank (3,3,j) := by decide
private theorem rank_check_3_4 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,4,j) → PairCompatible (state (3,4,j)) a b →
  (pairChild (state (3,4,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,4,j) a b) ∧ rank (successor (3,4,j) a b)<rank (3,4,j) := by decide
private theorem rank_check_3_5 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,5,j) → PairCompatible (state (3,5,j)) a b →
  (pairChild (state (3,5,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,5,j) a b) ∧ rank (successor (3,5,j) a b)<rank (3,5,j) := by decide
private theorem rank_check_3_6 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,6,j) → PairCompatible (state (3,6,j)) a b →
  (pairChild (state (3,6,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,6,j) a b) ∧ rank (successor (3,6,j) a b)<rank (3,6,j) := by decide
private theorem rank_check_3_7 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,7,j) → PairCompatible (state (3,7,j)) a b →
  (pairChild (state (3,7,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,7,j) a b) ∧ rank (successor (3,7,j) a b)<rank (3,7,j) := by decide
private theorem rank_check_3_8 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,8,j) → PairCompatible (state (3,8,j)) a b →
  (pairChild (state (3,8,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,8,j) a b) ∧ rank (successor (3,8,j) a b)<rank (3,8,j) := by decide
private theorem rank_check_3_9 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,9,j) → PairCompatible (state (3,9,j)) a b →
  (pairChild (state (3,9,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,9,j) a b) ∧ rank (successor (3,9,j) a b)<rank (3,9,j) := by decide
private theorem rank_check_3_10 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,10,j) → PairCompatible (state (3,10,j)) a b →
  (pairChild (state (3,10,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,10,j) a b) ∧ rank (successor (3,10,j) a b)<rank (3,10,j) := by decide
private theorem rank_check_3_11 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,11,j) → PairCompatible (state (3,11,j)) a b →
  (pairChild (state (3,11,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,11,j) a b) ∧ rank (successor (3,11,j) a b)<rank (3,11,j) := by decide
private theorem rank_check_3_12 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,12,j) → PairCompatible (state (3,12,j)) a b →
  (pairChild (state (3,12,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,12,j) a b) ∧ rank (successor (3,12,j) a b)<rank (3,12,j) := by decide
private theorem rank_check_3_13 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,13,j) → PairCompatible (state (3,13,j)) a b →
  (pairChild (state (3,13,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,13,j) a b) ∧ rank (successor (3,13,j) a b)<rank (3,13,j) := by decide
private theorem rank_check_3_14 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,14,j) → PairCompatible (state (3,14,j)) a b →
  (pairChild (state (3,14,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,14,j) a b) ∧ rank (successor (3,14,j) a b)<rank (3,14,j) := by decide
private theorem rank_check_3_15 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,15,j) → PairCompatible (state (3,15,j)) a b →
  (pairChild (state (3,15,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,15,j) a b) ∧ rank (successor (3,15,j) a b)<rank (3,15,j) := by decide
private theorem rank_check_3_16 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,16,j) → PairCompatible (state (3,16,j)) a b →
  (pairChild (state (3,16,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,16,j) a b) ∧ rank (successor (3,16,j) a b)<rank (3,16,j) := by decide
private theorem rank_check_3_17 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,17,j) → PairCompatible (state (3,17,j)) a b →
  (pairChild (state (3,17,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,17,j) a b) ∧ rank (successor (3,17,j) a b)<rank (3,17,j) := by decide
private theorem rank_check_3_18 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,18,j) → PairCompatible (state (3,18,j)) a b →
  (pairChild (state (3,18,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,18,j) a b) ∧ rank (successor (3,18,j) a b)<rank (3,18,j) := by decide
private theorem rank_check_3_19 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,19,j) → PairCompatible (state (3,19,j)) a b →
  (pairChild (state (3,19,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,19,j) a b) ∧ rank (successor (3,19,j) a b)<rank (3,19,j) := by decide
private theorem rank_check_3_20 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,20,j) → PairCompatible (state (3,20,j)) a b →
  (pairChild (state (3,20,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,20,j) a b) ∧ rank (successor (3,20,j) a b)<rank (3,20,j) := by decide
private theorem rank_check_3_21 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,21,j) → PairCompatible (state (3,21,j)) a b →
  (pairChild (state (3,21,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,21,j) a b) ∧ rank (successor (3,21,j) a b)<rank (3,21,j) := by decide
private theorem rank_check_3_22 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,22,j) → PairCompatible (state (3,22,j)) a b →
  (pairChild (state (3,22,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,22,j) a b) ∧ rank (successor (3,22,j) a b)<rank (3,22,j) := by decide
private theorem rank_check_3_23 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,23,j) → PairCompatible (state (3,23,j)) a b →
  (pairChild (state (3,23,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,23,j) a b) ∧ rank (successor (3,23,j) a b)<rank (3,23,j) := by decide
private theorem rank_check_3_24 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,24,j) → PairCompatible (state (3,24,j)) a b →
  (pairChild (state (3,24,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,24,j) a b) ∧ rank (successor (3,24,j) a b)<rank (3,24,j) := by decide
private theorem rank_check_3_25 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,25,j) → PairCompatible (state (3,25,j)) a b →
  (pairChild (state (3,25,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,25,j) a b) ∧ rank (successor (3,25,j) a b)<rank (3,25,j) := by decide
private theorem rank_check_3_26 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,26,j) → PairCompatible (state (3,26,j)) a b →
  (pairChild (state (3,26,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,26,j) a b) ∧ rank (successor (3,26,j) a b)<rank (3,26,j) := by decide
private theorem rank_check_3_27 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,27,j) → PairCompatible (state (3,27,j)) a b →
  (pairChild (state (3,27,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,27,j) a b) ∧ rank (successor (3,27,j) a b)<rank (3,27,j) := by decide
private theorem rank_check_3_28 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,28,j) → PairCompatible (state (3,28,j)) a b →
  (pairChild (state (3,28,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,28,j) a b) ∧ rank (successor (3,28,j) a b)<rank (3,28,j) := by decide
private theorem rank_check_3_29 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,29,j) → PairCompatible (state (3,29,j)) a b →
  (pairChild (state (3,29,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,29,j) a b) ∧ rank (successor (3,29,j) a b)<rank (3,29,j) := by decide
private theorem rank_check_3_30 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,30,j) → PairCompatible (state (3,30,j)) a b →
  (pairChild (state (3,30,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,30,j) a b) ∧ rank (successor (3,30,j) a b)<rank (3,30,j) := by decide
private theorem rank_check_3_31 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,31,j) → PairCompatible (state (3,31,j)) a b →
  (pairChild (state (3,31,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,31,j) a b) ∧ rank (successor (3,31,j) a b)<rank (3,31,j) := by decide
private theorem rank_check_3_32 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,32,j) → PairCompatible (state (3,32,j)) a b →
  (pairChild (state (3,32,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,32,j) a b) ∧ rank (successor (3,32,j) a b)<rank (3,32,j) := by decide
private theorem rank_check_3_33 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,33,j) → PairCompatible (state (3,33,j)) a b →
  (pairChild (state (3,33,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,33,j) a b) ∧ rank (successor (3,33,j) a b)<rank (3,33,j) := by decide
private theorem rank_check_3_34 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,34,j) → PairCompatible (state (3,34,j)) a b →
  (pairChild (state (3,34,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,34,j) a b) ∧ rank (successor (3,34,j) a b)<rank (3,34,j) := by decide
private theorem rank_check_3_35 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,35,j) → PairCompatible (state (3,35,j)) a b →
  (pairChild (state (3,35,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,35,j) a b) ∧ rank (successor (3,35,j) a b)<rank (3,35,j) := by decide
private theorem rank_check_3_36 : ∀ j : Colour,∀ a b : Fin 7,
  0<rank (3,36,j) → PairCompatible (state (3,36,j)) a b →
  (pairChild (state (3,36,j)) a b).2.1 ∈ binaryCarries →
  0<rank (successor (3,36,j) a b) ∧ rank (successor (3,36,j) a b)<rank (3,36,j) := by decide
theorem rank_decreases (s : StateId) (a b : Fin 7) (h : 0<rank s)
    (hc : PairCompatible (state s) a b) (hq : (pairChild (state s) a b).2.1 ∈ binaryCarries) :
    0<rank (successor s a b) ∧ rank (successor s a b)<rank s := by
  rcases s with ⟨i,k,j⟩
  fin_cases i <;> fin_cases k
  · exact rank_check_0_0 j a b h hc hq
  · exact rank_check_0_1 j a b h hc hq
  · exact rank_check_0_2 j a b h hc hq
  · exact rank_check_0_3 j a b h hc hq
  · exact rank_check_0_4 j a b h hc hq
  · exact rank_check_0_5 j a b h hc hq
  · exact rank_check_0_6 j a b h hc hq
  · exact rank_check_0_7 j a b h hc hq
  · exact rank_check_0_8 j a b h hc hq
  · exact rank_check_0_9 j a b h hc hq
  · exact rank_check_0_10 j a b h hc hq
  · exact rank_check_0_11 j a b h hc hq
  · exact rank_check_0_12 j a b h hc hq
  · exact rank_check_0_13 j a b h hc hq
  · exact rank_check_0_14 j a b h hc hq
  · exact rank_check_0_15 j a b h hc hq
  · exact rank_check_0_16 j a b h hc hq
  · exact rank_check_0_17 j a b h hc hq
  · exact rank_check_0_18 j a b h hc hq
  · exact rank_check_0_19 j a b h hc hq
  · exact rank_check_0_20 j a b h hc hq
  · exact rank_check_0_21 j a b h hc hq
  · exact rank_check_0_22 j a b h hc hq
  · exact rank_check_0_23 j a b h hc hq
  · exact rank_check_0_24 j a b h hc hq
  · exact rank_check_0_25 j a b h hc hq
  · exact rank_check_0_26 j a b h hc hq
  · exact rank_check_0_27 j a b h hc hq
  · exact rank_check_0_28 j a b h hc hq
  · exact rank_check_0_29 j a b h hc hq
  · exact rank_check_0_30 j a b h hc hq
  · exact rank_check_0_31 j a b h hc hq
  · exact rank_check_0_32 j a b h hc hq
  · exact rank_check_0_33 j a b h hc hq
  · exact rank_check_0_34 j a b h hc hq
  · exact rank_check_0_35 j a b h hc hq
  · exact rank_check_0_36 j a b h hc hq
  · exact rank_check_1_0 j a b h hc hq
  · exact rank_check_1_1 j a b h hc hq
  · exact rank_check_1_2 j a b h hc hq
  · exact rank_check_1_3 j a b h hc hq
  · exact rank_check_1_4 j a b h hc hq
  · exact rank_check_1_5 j a b h hc hq
  · exact rank_check_1_6 j a b h hc hq
  · exact rank_check_1_7 j a b h hc hq
  · exact rank_check_1_8 j a b h hc hq
  · exact rank_check_1_9 j a b h hc hq
  · exact rank_check_1_10 j a b h hc hq
  · exact rank_check_1_11 j a b h hc hq
  · exact rank_check_1_12 j a b h hc hq
  · exact rank_check_1_13 j a b h hc hq
  · exact rank_check_1_14 j a b h hc hq
  · exact rank_check_1_15 j a b h hc hq
  · exact rank_check_1_16 j a b h hc hq
  · exact rank_check_1_17 j a b h hc hq
  · exact rank_check_1_18 j a b h hc hq
  · exact rank_check_1_19 j a b h hc hq
  · exact rank_check_1_20 j a b h hc hq
  · exact rank_check_1_21 j a b h hc hq
  · exact rank_check_1_22 j a b h hc hq
  · exact rank_check_1_23 j a b h hc hq
  · exact rank_check_1_24 j a b h hc hq
  · exact rank_check_1_25 j a b h hc hq
  · exact rank_check_1_26 j a b h hc hq
  · exact rank_check_1_27 j a b h hc hq
  · exact rank_check_1_28 j a b h hc hq
  · exact rank_check_1_29 j a b h hc hq
  · exact rank_check_1_30 j a b h hc hq
  · exact rank_check_1_31 j a b h hc hq
  · exact rank_check_1_32 j a b h hc hq
  · exact rank_check_1_33 j a b h hc hq
  · exact rank_check_1_34 j a b h hc hq
  · exact rank_check_1_35 j a b h hc hq
  · exact rank_check_1_36 j a b h hc hq
  · exact rank_check_2_0 j a b h hc hq
  · exact rank_check_2_1 j a b h hc hq
  · exact rank_check_2_2 j a b h hc hq
  · exact rank_check_2_3 j a b h hc hq
  · exact rank_check_2_4 j a b h hc hq
  · exact rank_check_2_5 j a b h hc hq
  · exact rank_check_2_6 j a b h hc hq
  · exact rank_check_2_7 j a b h hc hq
  · exact rank_check_2_8 j a b h hc hq
  · exact rank_check_2_9 j a b h hc hq
  · exact rank_check_2_10 j a b h hc hq
  · exact rank_check_2_11 j a b h hc hq
  · exact rank_check_2_12 j a b h hc hq
  · exact rank_check_2_13 j a b h hc hq
  · exact rank_check_2_14 j a b h hc hq
  · exact rank_check_2_15 j a b h hc hq
  · exact rank_check_2_16 j a b h hc hq
  · exact rank_check_2_17 j a b h hc hq
  · exact rank_check_2_18 j a b h hc hq
  · exact rank_check_2_19 j a b h hc hq
  · exact rank_check_2_20 j a b h hc hq
  · exact rank_check_2_21 j a b h hc hq
  · exact rank_check_2_22 j a b h hc hq
  · exact rank_check_2_23 j a b h hc hq
  · exact rank_check_2_24 j a b h hc hq
  · exact rank_check_2_25 j a b h hc hq
  · exact rank_check_2_26 j a b h hc hq
  · exact rank_check_2_27 j a b h hc hq
  · exact rank_check_2_28 j a b h hc hq
  · exact rank_check_2_29 j a b h hc hq
  · exact rank_check_2_30 j a b h hc hq
  · exact rank_check_2_31 j a b h hc hq
  · exact rank_check_2_32 j a b h hc hq
  · exact rank_check_2_33 j a b h hc hq
  · exact rank_check_2_34 j a b h hc hq
  · exact rank_check_2_35 j a b h hc hq
  · exact rank_check_2_36 j a b h hc hq
  · exact rank_check_3_0 j a b h hc hq
  · exact rank_check_3_1 j a b h hc hq
  · exact rank_check_3_2 j a b h hc hq
  · exact rank_check_3_3 j a b h hc hq
  · exact rank_check_3_4 j a b h hc hq
  · exact rank_check_3_5 j a b h hc hq
  · exact rank_check_3_6 j a b h hc hq
  · exact rank_check_3_7 j a b h hc hq
  · exact rank_check_3_8 j a b h hc hq
  · exact rank_check_3_9 j a b h hc hq
  · exact rank_check_3_10 j a b h hc hq
  · exact rank_check_3_11 j a b h hc hq
  · exact rank_check_3_12 j a b h hc hq
  · exact rank_check_3_13 j a b h hc hq
  · exact rank_check_3_14 j a b h hc hq
  · exact rank_check_3_15 j a b h hc hq
  · exact rank_check_3_16 j a b h hc hq
  · exact rank_check_3_17 j a b h hc hq
  · exact rank_check_3_18 j a b h hc hq
  · exact rank_check_3_19 j a b h hc hq
  · exact rank_check_3_20 j a b h hc hq
  · exact rank_check_3_21 j a b h hc hq
  · exact rank_check_3_22 j a b h hc hq
  · exact rank_check_3_23 j a b h hc hq
  · exact rank_check_3_24 j a b h hc hq
  · exact rank_check_3_25 j a b h hc hq
  · exact rank_check_3_26 j a b h hc hq
  · exact rank_check_3_27 j a b h hc hq
  · exact rank_check_3_28 j a b h hc hq
  · exact rank_check_3_29 j a b h hc hq
  · exact rank_check_3_30 j a b h hc hq
  · exact rank_check_3_31 j a b h hc hq
  · exact rank_check_3_32 j a b h hc hq
  · exact rank_check_3_33 j a b h hc hq
  · exact rank_check_3_34 j a b h hc hq
  · exact rank_check_3_35 j a b h hc hq
  · exact rank_check_3_36 j a b h hc hq
abbrev WitnessId := Fin 190
def witnessDenominator : ℕ := 3
theorem witnessDenominator_pos : 0<witnessDenominator := by decide
def witnessState : WitnessId → StateId := ![(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,1,3),(0,2,1),(0,2,2),(0,2,3),(0,3,0),(0,3,1),(0,3,2),(0,4,1),(0,4,2),(0,4,3),(0,5,1),(0,6,1),(0,7,1),(0,8,1),(0,9,1),(0,10,0),(0,11,0),(0,12,0),(0,13,0),(0,14,0),(0,15,0),(0,16,0),(0,16,1),(0,16,3),(0,17,0),(0,18,0),(0,18,1),(0,18,2),(0,18,3),(0,19,0),(0,19,1),(0,19,2),(0,19,3),(0,20,0),(0,20,1),(0,20,2),(0,21,0),(0,21,1),(0,21,2),(0,21,3),(0,22,0),(0,23,0),(0,23,1),(0,24,0),(0,24,1),(0,25,0),(0,25,1),(0,25,2),(0,26,0),(0,26,1),(0,26,2),(0,26,3),(0,33,0),(0,35,0),(1,1,1),(1,3,1),(1,10,0),(1,10,2),(1,10,3),(1,11,0),(1,11,2),(1,11,3),(1,12,0),(1,12,2),(1,13,0),(1,13,2),(1,14,2),(1,15,0),(1,15,1),(1,16,0),(1,16,1),(1,17,0),(1,17,1),(1,17,2),(1,18,0),(1,18,1),(1,18,2),(1,18,3),(1,19,1),(1,19,2),(1,19,3),(1,20,0),(1,20,1),(1,20,2),(1,21,1),(1,21,2),(1,21,3),(1,27,0),(1,28,0),(1,29,0),(1,30,0),(1,31,0),(1,32,0),(1,33,0),(1,33,1),(1,34,0),(1,35,0),(1,35,1),(1,35,2),(1,35,3),(2,1,1),(2,1,2),(2,1,3),(2,10,0),(2,11,0),(2,15,0),(2,15,1),(2,15,3),(2,16,0),(2,16,1),(2,16,3),(2,17,0),(2,17,1),(2,17,2),(2,18,0),(2,18,1),(2,18,2),(2,18,3),(2,19,1),(2,19,2),(2,19,3),(2,22,1),(2,23,1),(2,24,1),(2,25,1),(2,26,1),(2,32,0),(2,33,0),(2,33,3),(2,34,0),(2,35,0),(2,35,2),(2,35,3),(2,36,0),(3,1,1),(3,1,2),(3,1,3),(3,3,2),(3,10,0),(3,15,0),(3,15,1),(3,17,0),(3,17,1),(3,17,2),(3,18,0),(3,18,1),(3,18,2),(3,18,3),(3,20,0),(3,20,2),(3,21,2),(3,25,1),(3,26,1),(3,32,0),(3,34,0),(3,35,0),(3,35,2),(3,35,3),(0,4,1),(0,25,0),(1,32,0),(0,11,0),(0,4,2),(2,25,1),(0,11,0),(0,4,1),(0,25,0),(2,32,0),(1,11,2),(0,16,0),(0,13,0),(0,8,1),(2,34,0),(1,16,1),(0,16,0),(1,13,0),(0,7,1),(0,20,0),(0,23,0),(1,28,0),(0,2,2),(1,20,1),(0,20,0),(0,23,1),(1,29,0),(1,32,0)]
def witnessA : WitnessId → Fin 7 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,0,1,1,0,1,1,0,0,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0,1,4,0,2,5,0,0,2,5,4,0,0,2,5,4,1,4,2,0,1,4,1,4,0,1,4,4]
def witnessB : WitnessId → Fin 7 := ![5,0,4,5,6,4,5,6,0,4,5,4,5,6,4,4,4,4,4,1,1,1,1,1,0,0,4,6,0,0,4,5,6,0,4,5,6,0,4,5,0,4,5,6,0,0,4,0,4,0,4,5,0,4,5,6,0,0,4,4,0,5,6,0,5,6,1,5,1,5,5,0,4,0,4,0,4,5,0,4,5,6,4,5,6,0,4,5,4,5,6,2,1,1,1,1,0,0,4,0,0,4,5,6,4,5,6,1,1,0,4,6,0,4,6,0,4,5,0,4,5,6,4,5,6,4,4,4,4,4,0,0,6,0,0,5,6,0,4,5,6,5,1,0,4,0,4,5,0,4,5,6,1,5,5,4,4,0,0,0,5,6,4,0,0,2,5,4,1,4,0,2,5,0,1,4,1,4,0,1,4,0,0,2,5,4,1,4,2,0]
def witnessNext : WitnessId → WitnessId := ![18,28,29,30,31,37,38,39,44,45,46,49,50,51,92,94,96,99,137,5,11,15,17,18,20,22,23,70,25,29,33,34,35,37,40,41,42,45,47,48,49,52,53,54,91,92,93,94,95,96,56,98,99,57,101,102,23,33,28,44,1,5,6,8,11,12,14,15,16,17,18,19,20,21,22,24,25,26,28,29,30,31,37,38,39,44,45,46,49,50,51,0,5,11,15,17,20,22,23,25,29,33,34,35,75,76,77,58,59,60,63,64,66,68,69,71,73,74,75,78,79,80,85,86,87,91,92,94,96,99,63,68,70,73,78,82,83,91,115,116,117,125,104,107,108,109,112,113,115,118,119,120,125,126,128,130,133,108,112,118,122,123,163,164,165,166,167,164,169,170,171,172,169,174,175,176,177,174,179,180,171,182,183,184,185,182,187,188,166,168]
def witnessNum : WitnessId → Z4 := ![![-2,-2,1,1],![-4,-1,-1,-1],![0,0,0,0],![-4,-1,-1,-1],![-4,-1,-1,-1],![-1,-1,-1,2],![-5,-2,-2,1],![8,5,2,2],![-5,-2,1,-2],![-1,-1,2,-1],![2,2,2,-1],![-1,-1,2,-1],![-11,-5,-2,-2],![-5,-2,1,-2],![-1,2,-1,-1],![-2,1,-2,1],![-1,2,-1,-1],![-1,2,-1,-1],![-2,1,1,-2],![-1,-1,-1,-1],![-1,-1,-1,2],![-2,-2,1,-2],![-1,-1,2,-1],![-2,-2,1,1],![-1,-1,-1,-1],![-1,-1,-1,2],![-2,-2,-2,1],![1,1,-2,1],![-1,-1,-1,-1],![0,0,0,0],![-1,-1,-1,-1],![-1,-1,-1,-1],![-1,-1,-1,-1],![-1,-1,-1,2],![-1,-1,-1,2],![-1,-1,-1,2],![-13,-7,-4,-1],![-1,-1,2,-1],![-2,-2,1,-2],![5,2,2,-1],![-1,-1,2,-1],![-1,-1,2,-1],![-7,-4,-1,-1],![-1,-1,2,-1],![-2,1,-2,-2],![-1,2,-1,-1],![2,2,-1,-1],![-2,1,-2,1],![2,2,-1,2],![-1,2,-1,-1],![-5,-2,-2,-2],![-2,1,-2,-2],![-1,2,-1,-1],![-4,-1,-1,-1],![-1,2,-1,-1],![-1,2,-1,-1],![-2,-2,-2,1],![-1,-1,-1,-1],![-1,-1,-1,-1],![-2,-2,1,-2],![-4,-4,-1,-1],![2,-1,-1,-1],![-5,-5,-2,-2],![-5,-5,-2,1],![2,-1,-1,2],![-17,-11,-5,-2],![2,-1,2,-1],![1,-2,1,-2],![2,-1,2,-1],![2,-1,2,-1],![1,-2,1,1],![-1,-1,-1,-1],![2,-1,-1,-1],![-2,-2,-2,1],![2,-1,-1,2],![-1,-1,-1,-1],![2,-1,-1,-1],![-2,-2,-2,-2],![-1,-1,-1,-1],![3,0,0,0],![-1,-1,-1,-1],![-1,-1,-1,-1],![2,-1,-1,2],![-2,-2,-2,1],![11,5,2,2],![-2,-2,1,-2],![2,-1,2,-1],![5,2,2,-1],![2,-1,2,-1],![-8,-5,-2,-2],![-2,-2,1,-2],![1,-2,-2,1],![2,-1,-1,-1],![2,-1,-1,2],![1,-2,1,-2],![2,-1,2,-1],![2,-1,-1,-1],![2,-1,-1,2],![1,-2,-2,1],![2,-1,-1,-1],![3,0,0,0],![2,-1,-1,-1],![2,-1,-1,-1],![2,-1,-1,-1],![-1,-1,-1,-1],![2,2,-1,-1],![-5,-2,-2,-2],![-1,-1,-1,-1],![-2,-2,-2,1],![-7,-4,-4,-1],![-8,-5,-5,-2],![5,2,-1,-1],![5,2,-1,2],![5,2,-1,2],![5,2,-1,2],![-1,-1,-1,-1],![-2,-2,-2,-2],![5,2,-1,-1],![-1,-1,-1,-1],![-1,-1,-1,-1],![6,3,0,0],![-1,-1,-1,-1],![-2,-2,-2,1],![5,2,-1,2],![11,5,2,2],![1,1,-2,-2],![2,2,-1,-1],![1,1,-2,1],![2,2,-1,-1],![2,2,-1,-1],![-8,-5,-5,-2],![5,2,-1,2],![4,1,-2,1],![-2,-2,-2,-2],![-1,-1,-1,-1],![5,2,-1,-1],![-2,-2,-2,-2],![1,1,-2,-2],![-1,-1,-1,-1],![-5,-2,-2,-2],![8,5,2,-1],![1,1,1,-2],![-1,-1,-1,-1],![-1,-1,-1,-1],![-2,-2,-2,-2],![-13,-7,-4,-4],![11,5,2,-1],![11,5,2,-1],![-1,-1,-1,-1],![-1,-1,-1,-1],![-1,-1,-1,-1],![12,6,3,0],![1,1,1,-2],![5,2,2,-1],![5,2,2,-1],![-17,-8,-5,-5],![-5,-2,-2,-2],![-2,-2,-2,-2],![11,5,2,-1],![-1,-1,-1,-1],![-2,-2,-2,-2],![11,5,2,-1],![-5,-2,1,-2],![-2,1,-2,-2],![1,-2,-2,1],![-2,-2,1,1],![-2,1,1,-2],![1,1,-2,-2],![-2,-2,-2,1],![-2,-2,1,1],![-2,1,1,-2],![1,1,-2,-2],![1,-2,-2,1],![-2,-2,-2,1],![-2,-2,1,1],![-2,1,1,-2],![1,1,-2,-2],![1,-2,-2,1],![1,1,-2,1],![1,-2,1,1],![-2,1,1,-2],![-2,-2,1,-2],![-2,1,-2,1],![1,-2,1,-2],![-2,1,-2,1],![1,-2,1,-2],![1,1,1,-2],![1,1,-2,1],![1,-2,1,1],![-2,-2,-2,-2]]
def referenceWitness : Fin 162 → WitnessId := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161]
theorem referenceWitness_state : ∀ k : Fin 162,witnessState (referenceWitness k)=liveId k := by decide
theorem witness_edges : ∀ k : WitnessId,
  PairCompatible (state (witnessState k)) (witnessA k) (witnessB k) ∧
  pairChild (state (witnessState k)) (witnessA k) (witnessB k)=state (witnessState (witnessNext k)) := by decide
theorem witness_arithmetic : ∀ k : WitnessId,
  witnessNum k=(witnessDenominator : ℤ) • digitVector (edgeDigit (witnessA k))+integerM (witnessNum (witnessNext k)) := by decide
def singletonId : Fin 38 → StateId := ![(0,0,2),(0,4,3),(0,6,1),(0,9,1),(0,12,0),(0,14,0),(0,16,1),(0,16,3),(0,20,1),(0,22,0),(0,24,0),(0,25,2),(1,3,1),(1,12,2),(1,14,2),(1,16,0),(1,17,2),(1,19,2),(1,20,0),(1,21,3),(1,27,0),(1,30,0),(1,33,1),(2,1,3),(2,11,0),(2,17,1),(2,19,1),(2,22,1),(2,24,1),(2,33,3),(2,35,3),(2,36,0),(3,1,2),(3,3,2),(3,15,1),(3,20,0),(3,32,0),(3,35,2)]
def singletonWitness : Fin 38 → WitnessId := ![0,13,15,18,21,23,26,27,38,44,47,51,59,67,70,73,77,83,85,90,91,94,98,106,108,116,122,125,127,132,136,137,139,141,144,152,157,160]
theorem singletonWitness_state : ∀ k : Fin 38,witnessState (singletonWitness k)=singletonId k := by decide
def singletonIndex (s : StateId) : Fin 38 := if s=(0,0,2) then 0 else if s=(0,4,3) then 1 else if s=(0,6,1) then 2 else if s=(0,9,1) then 3 else if s=(0,12,0) then 4 else if s=(0,14,0) then 5 else if s=(0,16,1) then 6 else if s=(0,16,3) then 7 else if s=(0,20,1) then 8 else if s=(0,22,0) then 9 else if s=(0,24,0) then 10 else if s=(0,25,2) then 11 else if s=(1,3,1) then 12 else if s=(1,12,2) then 13 else if s=(1,14,2) then 14 else if s=(1,16,0) then 15 else if s=(1,17,2) then 16 else if s=(1,19,2) then 17 else if s=(1,20,0) then 18 else if s=(1,21,3) then 19 else if s=(1,27,0) then 20 else if s=(1,30,0) then 21 else if s=(1,33,1) then 22 else if s=(2,1,3) then 23 else if s=(2,11,0) then 24 else if s=(2,17,1) then 25 else if s=(2,19,1) then 26 else if s=(2,22,1) then 27 else if s=(2,24,1) then 28 else if s=(2,33,3) then 29 else if s=(2,35,3) then 30 else if s=(2,36,0) then 31 else if s=(3,1,2) then 32 else if s=(3,3,2) then 33 else if s=(3,15,1) then 34 else if s=(3,20,0) then 35 else if s=(3,32,0) then 36 else 37
def IsSingletonState (s : StateId) : Prop := s ∈ Finset.univ.image singletonId
instance (s : StateId) : Decidable (IsSingletonState s) := by unfold IsSingletonState; infer_instance
theorem singletonIndex_correct : ∀ k : Fin 38,singletonIndex (singletonId k)=k := by decide
private theorem singleton_check_0 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 0)) a b →
  (pairChild (state (singletonId 0)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 0) a b)=0 →
  IsSingletonState (successor (singletonId 0) a b) ∧
  witnessNum (singletonWitness 0)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 0) a b)))) := by decide
private theorem singleton_check_1 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 1)) a b →
  (pairChild (state (singletonId 1)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 1) a b)=0 →
  IsSingletonState (successor (singletonId 1) a b) ∧
  witnessNum (singletonWitness 1)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 1) a b)))) := by decide
private theorem singleton_check_2 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 2)) a b →
  (pairChild (state (singletonId 2)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 2) a b)=0 →
  IsSingletonState (successor (singletonId 2) a b) ∧
  witnessNum (singletonWitness 2)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 2) a b)))) := by decide
private theorem singleton_check_3 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 3)) a b →
  (pairChild (state (singletonId 3)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 3) a b)=0 →
  IsSingletonState (successor (singletonId 3) a b) ∧
  witnessNum (singletonWitness 3)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 3) a b)))) := by decide
private theorem singleton_check_4 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 4)) a b →
  (pairChild (state (singletonId 4)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 4) a b)=0 →
  IsSingletonState (successor (singletonId 4) a b) ∧
  witnessNum (singletonWitness 4)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 4) a b)))) := by decide
private theorem singleton_check_5 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 5)) a b →
  (pairChild (state (singletonId 5)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 5) a b)=0 →
  IsSingletonState (successor (singletonId 5) a b) ∧
  witnessNum (singletonWitness 5)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 5) a b)))) := by decide
private theorem singleton_check_6 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 6)) a b →
  (pairChild (state (singletonId 6)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 6) a b)=0 →
  IsSingletonState (successor (singletonId 6) a b) ∧
  witnessNum (singletonWitness 6)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 6) a b)))) := by decide
private theorem singleton_check_7 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 7)) a b →
  (pairChild (state (singletonId 7)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 7) a b)=0 →
  IsSingletonState (successor (singletonId 7) a b) ∧
  witnessNum (singletonWitness 7)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 7) a b)))) := by decide
private theorem singleton_check_8 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 8)) a b →
  (pairChild (state (singletonId 8)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 8) a b)=0 →
  IsSingletonState (successor (singletonId 8) a b) ∧
  witnessNum (singletonWitness 8)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 8) a b)))) := by decide
private theorem singleton_check_9 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 9)) a b →
  (pairChild (state (singletonId 9)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 9) a b)=0 →
  IsSingletonState (successor (singletonId 9) a b) ∧
  witnessNum (singletonWitness 9)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 9) a b)))) := by decide
private theorem singleton_check_10 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 10)) a b →
  (pairChild (state (singletonId 10)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 10) a b)=0 →
  IsSingletonState (successor (singletonId 10) a b) ∧
  witnessNum (singletonWitness 10)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 10) a b)))) := by decide
private theorem singleton_check_11 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 11)) a b →
  (pairChild (state (singletonId 11)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 11) a b)=0 →
  IsSingletonState (successor (singletonId 11) a b) ∧
  witnessNum (singletonWitness 11)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 11) a b)))) := by decide
private theorem singleton_check_12 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 12)) a b →
  (pairChild (state (singletonId 12)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 12) a b)=0 →
  IsSingletonState (successor (singletonId 12) a b) ∧
  witnessNum (singletonWitness 12)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 12) a b)))) := by decide
private theorem singleton_check_13 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 13)) a b →
  (pairChild (state (singletonId 13)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 13) a b)=0 →
  IsSingletonState (successor (singletonId 13) a b) ∧
  witnessNum (singletonWitness 13)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 13) a b)))) := by decide
private theorem singleton_check_14 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 14)) a b →
  (pairChild (state (singletonId 14)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 14) a b)=0 →
  IsSingletonState (successor (singletonId 14) a b) ∧
  witnessNum (singletonWitness 14)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 14) a b)))) := by decide
private theorem singleton_check_15 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 15)) a b →
  (pairChild (state (singletonId 15)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 15) a b)=0 →
  IsSingletonState (successor (singletonId 15) a b) ∧
  witnessNum (singletonWitness 15)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 15) a b)))) := by decide
private theorem singleton_check_16 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 16)) a b →
  (pairChild (state (singletonId 16)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 16) a b)=0 →
  IsSingletonState (successor (singletonId 16) a b) ∧
  witnessNum (singletonWitness 16)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 16) a b)))) := by decide
private theorem singleton_check_17 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 17)) a b →
  (pairChild (state (singletonId 17)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 17) a b)=0 →
  IsSingletonState (successor (singletonId 17) a b) ∧
  witnessNum (singletonWitness 17)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 17) a b)))) := by decide
private theorem singleton_check_18 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 18)) a b →
  (pairChild (state (singletonId 18)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 18) a b)=0 →
  IsSingletonState (successor (singletonId 18) a b) ∧
  witnessNum (singletonWitness 18)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 18) a b)))) := by decide
private theorem singleton_check_19 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 19)) a b →
  (pairChild (state (singletonId 19)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 19) a b)=0 →
  IsSingletonState (successor (singletonId 19) a b) ∧
  witnessNum (singletonWitness 19)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 19) a b)))) := by decide
private theorem singleton_check_20 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 20)) a b →
  (pairChild (state (singletonId 20)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 20) a b)=0 →
  IsSingletonState (successor (singletonId 20) a b) ∧
  witnessNum (singletonWitness 20)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 20) a b)))) := by decide
private theorem singleton_check_21 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 21)) a b →
  (pairChild (state (singletonId 21)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 21) a b)=0 →
  IsSingletonState (successor (singletonId 21) a b) ∧
  witnessNum (singletonWitness 21)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 21) a b)))) := by decide
private theorem singleton_check_22 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 22)) a b →
  (pairChild (state (singletonId 22)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 22) a b)=0 →
  IsSingletonState (successor (singletonId 22) a b) ∧
  witnessNum (singletonWitness 22)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 22) a b)))) := by decide
private theorem singleton_check_23 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 23)) a b →
  (pairChild (state (singletonId 23)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 23) a b)=0 →
  IsSingletonState (successor (singletonId 23) a b) ∧
  witnessNum (singletonWitness 23)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 23) a b)))) := by decide
private theorem singleton_check_24 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 24)) a b →
  (pairChild (state (singletonId 24)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 24) a b)=0 →
  IsSingletonState (successor (singletonId 24) a b) ∧
  witnessNum (singletonWitness 24)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 24) a b)))) := by decide
private theorem singleton_check_25 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 25)) a b →
  (pairChild (state (singletonId 25)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 25) a b)=0 →
  IsSingletonState (successor (singletonId 25) a b) ∧
  witnessNum (singletonWitness 25)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 25) a b)))) := by decide
private theorem singleton_check_26 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 26)) a b →
  (pairChild (state (singletonId 26)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 26) a b)=0 →
  IsSingletonState (successor (singletonId 26) a b) ∧
  witnessNum (singletonWitness 26)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 26) a b)))) := by decide
private theorem singleton_check_27 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 27)) a b →
  (pairChild (state (singletonId 27)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 27) a b)=0 →
  IsSingletonState (successor (singletonId 27) a b) ∧
  witnessNum (singletonWitness 27)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 27) a b)))) := by decide
private theorem singleton_check_28 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 28)) a b →
  (pairChild (state (singletonId 28)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 28) a b)=0 →
  IsSingletonState (successor (singletonId 28) a b) ∧
  witnessNum (singletonWitness 28)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 28) a b)))) := by decide
private theorem singleton_check_29 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 29)) a b →
  (pairChild (state (singletonId 29)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 29) a b)=0 →
  IsSingletonState (successor (singletonId 29) a b) ∧
  witnessNum (singletonWitness 29)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 29) a b)))) := by decide
private theorem singleton_check_30 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 30)) a b →
  (pairChild (state (singletonId 30)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 30) a b)=0 →
  IsSingletonState (successor (singletonId 30) a b) ∧
  witnessNum (singletonWitness 30)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 30) a b)))) := by decide
private theorem singleton_check_31 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 31)) a b →
  (pairChild (state (singletonId 31)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 31) a b)=0 →
  IsSingletonState (successor (singletonId 31) a b) ∧
  witnessNum (singletonWitness 31)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 31) a b)))) := by decide
private theorem singleton_check_32 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 32)) a b →
  (pairChild (state (singletonId 32)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 32) a b)=0 →
  IsSingletonState (successor (singletonId 32) a b) ∧
  witnessNum (singletonWitness 32)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 32) a b)))) := by decide
private theorem singleton_check_33 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 33)) a b →
  (pairChild (state (singletonId 33)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 33) a b)=0 →
  IsSingletonState (successor (singletonId 33) a b) ∧
  witnessNum (singletonWitness 33)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 33) a b)))) := by decide
private theorem singleton_check_34 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 34)) a b →
  (pairChild (state (singletonId 34)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 34) a b)=0 →
  IsSingletonState (successor (singletonId 34) a b) ∧
  witnessNum (singletonWitness 34)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 34) a b)))) := by decide
private theorem singleton_check_35 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 35)) a b →
  (pairChild (state (singletonId 35)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 35) a b)=0 →
  IsSingletonState (successor (singletonId 35) a b) ∧
  witnessNum (singletonWitness 35)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 35) a b)))) := by decide
private theorem singleton_check_36 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 36)) a b →
  (pairChild (state (singletonId 36)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 36) a b)=0 →
  IsSingletonState (successor (singletonId 36) a b) ∧
  witnessNum (singletonWitness 36)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 36) a b)))) := by decide
private theorem singleton_check_37 : ∀ a b : Fin 7,
  PairCompatible (state (singletonId 37)) a b →
  (pairChild (state (singletonId 37)) a b).2.1 ∈ binaryCarries →
  rank (successor (singletonId 37) a b)=0 →
  IsSingletonState (successor (singletonId 37) a b) ∧
  witnessNum (singletonWitness 37)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
    integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId 37) a b)))) := by decide
theorem singleton_branches (k : Fin 38) (a b : Fin 7)
    (hc : PairCompatible (state (singletonId k)) a b)
    (hq : (pairChild (state (singletonId k)) a b).2.1 ∈ binaryCarries)
    (hr : rank (successor (singletonId k) a b)=0) :
    IsSingletonState (successor (singletonId k) a b) ∧
    witnessNum (singletonWitness k)=(witnessDenominator : ℤ) • digitVector (edgeDigit a)+
      integerM (witnessNum (singletonWitness (singletonIndex (successor (singletonId k) a b)))) := by
  fin_cases k
  · exact singleton_check_0 a b hc hq hr
  · exact singleton_check_1 a b hc hq hr
  · exact singleton_check_2 a b hc hq hr
  · exact singleton_check_3 a b hc hq hr
  · exact singleton_check_4 a b hc hq hr
  · exact singleton_check_5 a b hc hq hr
  · exact singleton_check_6 a b hc hq hr
  · exact singleton_check_7 a b hc hq hr
  · exact singleton_check_8 a b hc hq hr
  · exact singleton_check_9 a b hc hq hr
  · exact singleton_check_10 a b hc hq hr
  · exact singleton_check_11 a b hc hq hr
  · exact singleton_check_12 a b hc hq hr
  · exact singleton_check_13 a b hc hq hr
  · exact singleton_check_14 a b hc hq hr
  · exact singleton_check_15 a b hc hq hr
  · exact singleton_check_16 a b hc hq hr
  · exact singleton_check_17 a b hc hq hr
  · exact singleton_check_18 a b hc hq hr
  · exact singleton_check_19 a b hc hq hr
  · exact singleton_check_20 a b hc hq hr
  · exact singleton_check_21 a b hc hq hr
  · exact singleton_check_22 a b hc hq hr
  · exact singleton_check_23 a b hc hq hr
  · exact singleton_check_24 a b hc hq hr
  · exact singleton_check_25 a b hc hq hr
  · exact singleton_check_26 a b hc hq hr
  · exact singleton_check_27 a b hc hq hr
  · exact singleton_check_28 a b hc hq hr
  · exact singleton_check_29 a b hc hq hr
  · exact singleton_check_30 a b hc hq hr
  · exact singleton_check_31 a b hc hq hr
  · exact singleton_check_32 a b hc hq hr
  · exact singleton_check_33 a b hc hq hr
  · exact singleton_check_34 a b hc hq hr
  · exact singleton_check_35 a b hc hq hr
  · exact singleton_check_36 a b hc hq hr
  · exact singleton_check_37 a b hc hq hr
def rootPairId (r : Fin 12) (i j : Colour) : StateId := (i,carryIndex (rootAt r),j)
theorem root_carry_mem : ∀ r : Fin 12,rootAt r ∈ binaryCarries := by decide
theorem rootPairId_spec (r : Fin 12) (i j : Colour) : state (rootPairId r i j)=(i,rootAt r,j) := by
  simp only [state,rootPairId,carryIndex_spec (root_carry_mem r)]
def retainedRootCharts : Finset (Fin 12 × Colour × Colour) :=
  Finset.univ.filter (fun p => rank (rootPairId p.1 p.2.1 p.2.2)=0 ∧ ¬IsSingletonState (rootPairId p.1 p.2.1 p.2.2))
theorem retainedRootCharts_card : retainedRootCharts.card=36 := by decide
theorem nonemptyRootCharts_count : (Finset.univ.filter (fun p : Fin 12 × Colour × Colour => rank (rootPairId p.1 p.2.1 p.2.2)=0)).card=46 := by decide
theorem singletonRootCharts_count : (Finset.univ.filter (fun p : Fin 12 × Colour × Colour => IsSingletonState (rootPairId p.1 p.2.1 p.2.2))).card=10 := by decide
def absorptionWitness (r : Fin 12) (i j : Colour) : WitnessId := if r=1 ∧ i=0 ∧ j=3 then 162 else if r=3 ∧ i=2 ∧ j=0 then 168 else if r=5 ∧ i=0 ∧ j=1 then 173 else if r=5 ∧ i=0 ∧ j=3 then 178 else if r=5 ∧ i=1 ∧ j=0 then 173 else if r=6 ∧ i=0 ∧ j=1 then 181 else if r=6 ∧ i=1 ∧ j=0 then 181 else if r=6 ∧ i=3 ∧ j=0 then 186 else if r=8 ∧ i=0 ∧ j=2 then 163 else if r=10 ∧ i=3 ∧ j=0 then 189 else 0
theorem root_absorption_check : ∀ r : Fin 12,∀ i j : Colour,
  IsSingletonState (rootPairId r i j) →
  let w := absorptionWitness r i j;
  ∃ a b : Colour,(r,a,b) ∈ retainedRootCharts ∧ witnessState w=rootPairId r a b ∧
    witnessNum w=witnessNum (singletonWitness (singletonIndex (rootPairId r i j))) := by decide
end RauzyN4.Coloured.Kernel

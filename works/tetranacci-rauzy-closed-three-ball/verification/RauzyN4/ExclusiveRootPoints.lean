import RauzyN4.ExclusiveWordData

/-! Points in the actual roots that belong to no third lattice tile. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem twentyEight_expansion_bound {q : Z4} (hq : q ∈ twentyEightCarries) :
    |expansion (latticeVec q)| ≤ 2 := by
  simp only [twentyEightCarries,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [expansion,latticeVec,abs_le] <;> (try constructor) <;>
    linarith only [b_lower,b_upper,b_power2_lower,b_power2_upper,b_power3_lower,b_power3_upper]

theorem actual_carry_mem_from_twentyEight {q : Z4} {d e : Digits}
    (hq : q ∈ twentyEightCarries) (h : originalCode e-originalCode d=proj q) (n : ℕ) :
    intCarry q d e n ∈ twentyEightCarries :=
  intCarry_mem_twentyEight q d e hq
    (intCarry_finite_bound (twentyEight_expansion_bound hq) h) n

theorem pairVector_codes (i : Fin 14) :
    ∃ p : Digits × Digits,originalCode p.2-originalCode p.1=proj (pairVector i) := by
  obtain ⟨x,hx⟩ := pairSet_nonempty i
  rw [pairSet_eq] at hx
  obtain ⟨e,_,he⟩ := hx.1
  obtain ⟨d,_,hd⟩ := hx.2
  refine ⟨(d,e),?_⟩
  rw [he,hd]
  abel

theorem carry_pair_codes {q : Z4} (hq : q ∈ twentyEightCarries) :
    ∃ p : Digits × Digits,originalCode p.2-originalCode p.1=proj q := by
  obtain ⟨i,hi⟩ := carry_pair_lookup hq
  obtain ⟨p,hp⟩ := pairVector_codes i
  rcases hi with rfl|rfl
  · exact ⟨p,hp⟩
  · refine ⟨(p.2,p.1),?_⟩
    rw [proj_neg,← hp]
    abel

def exclusiveTailPair (i : Fin 20) : Digits × Digits :=
  Classical.choose (carry_pair_codes (exclusiveWord_final_valid i))

theorem exclusiveTailPair_spec (i : Fin 20) :
    originalCode (exclusiveTailPair i).2-originalCode (exclusiveTailPair i).1=
      proj (wordCarry (exclusiveCarry i) (exclusiveWord i)) :=
  Classical.choose_spec (carry_pair_codes (exclusiveWord_final_valid i))

def exclusiveLower (i : Fin 20) : Digits := prefixLeft (exclusiveWord i) (exclusiveTailPair i).1
def exclusiveUpper (i : Fin 20) : Digits := prefixRight (exclusiveWord i) (exclusiveTailPair i).2
def exclusivePoint (i : Fin 20) : R4 := originalCode (exclusiveUpper i)

theorem exclusivePoint_difference (i : Fin 20) :
    exclusivePoint i-originalCode (exclusiveLower i)=proj (exclusiveCarry i) :=
  prefix_difference _ _ _ _ (exclusiveTailPair_spec i)

theorem exclusivePoint_mem_tile (i : Fin 20) : exclusivePoint i ∈ originalTile := binary_code_mem_tile _

theorem exclusivePoint_mem_shifted (i : Fin 20) : exclusivePoint i ∈ shiftedSet (exclusiveCarry i) := by
  change exclusivePoint i-proj (exclusiveCarry i) ∈ originalTile
  rw [← exclusivePoint_difference]
  simpa using binary_code_mem_tile (exclusiveLower i)

theorem exclusivePoint_no_third (i : Fin 20) {r : Z4}
    (hr : r ∈ twentyEightCarries) (hrq : r-exclusiveCarry i ∈ twentyEightCarries) :
    exclusivePoint i ∉ shiftedSet r := by
  rintro ⟨f,_,hf⟩
  have he : originalCode (exclusiveUpper i)-originalCode f=proj r := by
    rw [hf]
    change exclusivePoint i-(exclusivePoint i-proj r)=proj r
    abel
  have hd : originalCode (exclusiveLower i)-originalCode f=proj (r-exclusiveCarry i) := by
    rw [proj_sub]
    have hq := exclusivePoint_difference i
    change exclusivePoint i-originalCode (exclusiveLower i)=_ at hq
    change exclusivePoint i-originalCode f=_ at he
    rw [← hq,← he]
    abel
  have h1 := actual_carry_mem_from_twentyEight hr he
  have h2 := actual_carry_mem_from_twentyEight hrq hd
  have hs := observer_sound (exclusiveWord i) (exclusiveCarry i) r (possibleThird (exclusiveCarry i))
    (exclusiveTailPair i).1 (exclusiveTailPair i).2 f (Finset.mem_filter.mpr ⟨hr,hrq⟩) h1 h2
  rw [exclusiveWord_checked] at hs
  simpa using hs

def rootExclusivePoint (r : Fin 12) : R4 := exclusivePoint (rootExclusiveIndex r)

theorem rootExclusivePoint_mem (r : Fin 12) : rootExclusivePoint r ∈ rootContact r := by
  refine ⟨exclusivePoint_mem_tile _,?_⟩
  have hh := exclusivePoint_mem_shifted (rootExclusiveIndex r)
  rw [rootExclusiveIndex_binding,shiftedSet_of_A3
    (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem r))).1] at hh
  exact hh

theorem rootExclusivePoint_no_other (r : Fin 12) {q : Z4}
    (hq : IsA3 q) (hq0 : q ≠ 0) (hqr : q ≠ rootAt r) : rootExclusivePoint r ∉ translatedTile q := by
  intro hxq
  have hx := rootExclusivePoint_mem r
  have ha := (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem r))).1
  have hN : q ∈ eighteenShifts := (complete_neighbor_classification q).mp ⟨hq,hq0,⟨_,hx.1,hxq⟩⟩
  have hd : Contact (q-rootAt r) := by
    refine ⟨rootExclusivePoint r-latticeVec (rootAt r),hx.2,rootExclusivePoint r-latticeVec q,hxq,?_⟩
    rw [latticeVec_sub]
    abel
  have hD := neighbor_mem_eighteen ⟨IsA3_sub hq ha,sub_ne_zero.mpr hqr,hd⟩
  have hn := exclusivePoint_no_third (rootExclusiveIndex r) (eighteen_subset_carries hN)
    (by rw [rootExclusiveIndex_binding]; exact eighteen_subset_carries hD)
  apply hn
  rw [shiftedSet_of_A3 hq]
  exact hxq

end RauzyN4

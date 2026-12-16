import RauzyN4.ExclusiveRootPoints

/-! Exclusion of third original tracks is preserved under the exact core
subdivision, including the branches whose two primary tracks are swapped. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 3000000

def NoThird (q : Z4) (x : R4) : Prop :=
  ∀ r : Z4,r ∈ twentyEightCarries → r-q ∈ twentyEightCarries → x ∉ shiftedSet r

theorem noThird_neg {q : Z4} {x : R4} (h : NoThird q x) : NoThird (-q) (x-proj q) := by
  intro r hr hrq hx
  have hshift : r-(-q)=r+q := by abel
  rw [hshift] at hrq
  have hh : (r+q)-q=r := by abel
  apply h (r+q) hrq (by rwa [hh])
  change x-proj (r+q) ∈ originalTile
  change (x-proj q)-proj r ∈ originalTile at hx
  rw [proj_add]
  have he : x-(proj r+proj q)=(x-proj q)-proj r := by abel
  rwa [he]

theorem noThird_prefix {q : Z4} (hq : q ∈ twentyEightCarries) (a b : Bool) (d e : Digits)
    (hde : originalCode e-originalCode d=proj (carryNext q a b))
    (hN : NoThird (carryNext q a b) (originalCode e)) :
    NoThird q (originalCode (cons b e)) := by
  intro r hr hrq hxr
  obtain ⟨f,_,hf⟩ := hxr
  have hup : originalCode (cons b e)-originalCode f=proj r := by rw [hf]; abel
  have hp : originalCode (cons b e)-originalCode (cons a d)=proj q :=
    prefix_difference q [(a,b)] d e hde
  have hlow : originalCode (cons a d)-originalCode f=proj (r-q) := by
    rw [proj_sub,← hup,← hp]
    abel
  have h1 := actual_carry_mem_from_twentyEight hr hup 1
  have h2 := actual_carry_mem_from_twentyEight hrq hlow 1
  let r' := carryNext r (f 0) b
  have hr' : r' ∈ twentyEightCarries := h1
  have hrq' : r'-carryNext q a b ∈ twentyEightCarries := by
    dsimp [r']
    rw [carryNext_difference]
    exact h2
  apply hN r' hr' hrq'
  have ht := intCarry_projection_tail f (cons b e) hup 1
  simp only [intCarry,cons_zero,drop_one_cons] at ht
  change proj r'=originalCode e-originalCode (drop 1 f) at ht
  change originalCode e-proj r' ∈ originalTile
  rw [ht]
  simpa using binary_code_mem_tile (drop 1 f)

theorem core_exclusive_nonempty (i : Fin 10) :
    ∃ x ∈ coreSet i,NoThird (pairVector (corePair i)) x := by
  refine ⟨exclusivePoint (coreExclusiveIndex i),?_,?_⟩
  · rw [coreSet,pairSet_eq]
    refine ⟨exclusivePoint_mem_tile _,?_⟩
    have h := exclusivePoint_mem_shifted (coreExclusiveIndex i)
    rwa [coreExclusiveIndex_binding] at h
  · intro r hr hrq
    apply exclusivePoint_no_third (coreExclusiveIndex i) hr
    rwa [coreExclusiveIndex_binding]

theorem coreBranch_preserves_noThird (i : Fin 10) (k : Fin 3) {y : R4}
    (hy : y ∈ coreSet (coreNext i k))
    (hN : NoThird (pairVector (corePair (coreNext i k))) y) :
    NoThird (pairVector (corePair i)) (branchAffine (pairLabel (coreEdge i k)) y) := by
  let e := coreEdge i k
  let q := pairVector (corePair i)
  let t := pairVector (corePair (coreNext i k))
  have hym : y ∈ originalTile ∧ y ∈ shiftedSet t := by
    change y ∈ pairSet _ at hy
    rwa [pairSet_eq] at hy
  obtain ⟨upper,_,hu⟩ := hym.1
  obtain ⟨lower,_,hl⟩ := hym.2
  have hnext := coreBranch_next_carry i k
  have hpos := congrArg proj (coreBranch_upper_position i k)
  simp only [proj_digitVector,proj_add,proj_integerM] at hpos
  cases hrev : coreReverses i k
  · simp only [hrev,Bool.false_eq_true,ite_false,proj_zero,H_zero,add_zero] at hpos hnext
    have hp : branchAffine (pairLabel e) y=originalCode (cons (pairBits e 0) upper) := by
      rw [code_cons,hu]
      change proj (pairLabel e)+H y=_
      rw [hpos]
    rw [hp]
    apply noThird_prefix (corePair_in_twentyEight i) (pairBits e 1) (pairBits e 0) lower upper
    · rw [hnext,hu,hl]
      abel
    · rw [hnext,hu]
      exact hN
  · simp only [hrev,ite_true] at hpos hnext
    have hp : branchAffine (pairLabel e) y=originalCode (cons (pairBits e 0) lower) := by
      rw [code_cons,hl]
      have hs : H (y-proj t)=H y-H (proj t) := by simp [H,M_sub,P_sub]
      rw [hs,hpos]
      change proj (pairLabel e)+H y=(proj (pairLabel e)+H (proj t))+(H y-H (proj t))
      abel
    rw [hp]
    apply noThird_prefix (corePair_in_twentyEight i) (pairBits e 1) (pairBits e 0) upper lower
    · rw [hnext,hu,hl,proj_neg]
      abel
    · rw [hnext,hl]
      exact noThird_neg hN

end RauzyN4

import RauzyN4.CompactCoinduction

/-! Exact binary subdivision semantics for projected integer configurations.
The family always refers to complete ORIGINAL tiles, never finite approximants. -/
noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 4000000

abbrev Positions := Fin 6 → Z4
abbrev DigitChoice := Fin 6 → Bool

def familySet (Q : Positions) : Set R4 := {x | ∀ i,x ∈ shiftedSet (Q i)}

theorem familySet_isClosed (Q : Positions) : IsClosed (familySet Q) := by
  have he : familySet Q=⋂ i,shiftedSet (Q i) := by ext x; simp [familySet]
  rw [he]
  exact isClosed_iInter (fun i => shiftedSet_isClosed (Q i))

theorem familySet_subset_tile {Q : Positions} (h0 : Q 0=0) : familySet Q ⊆ originalTile := by
  intro x hx
  have h := hx 0
  rwa [h0,shiftedSet_zero] at h

theorem familySet_isCompact {Q : Positions} (h0 : Q 0=0) : IsCompact (familySet Q) :=
  originalTile_isCompact.of_isClosed_subset (familySet_isClosed Q) (familySet_subset_tile h0)

def digitVector (a : Bool) : Z4 := if a then intE0 else 0

@[simp] theorem proj_digitVector (a : Bool) : proj (digitVector a)=(if a then (1 : ℝ) else 0) • v := by
  cases a <;> simp [digitVector]

def branchAffine (l : Z4) (x : R4) : R4 := proj l+H x

theorem continuous_branchAffine (l : Z4) : Continuous (branchAffine l) :=
  continuous_const.add continuous_H

theorem branchAffine_injOn (l : Z4) : Set.InjOn (branchAffine l) stablePlane := by
  intro x hx y hy he
  apply H_injective_on_plane hx hy
  exact add_left_cancel he

def BranchMatch (Q : Positions) (d : DigitChoice) (R : Positions) (l : Z4) : Prop :=
  (∀ i,∃ j,Q i+digitVector (d i)=l+integerM (R j)) ∧
  (∀ j,∃ i,Q i+digitVector (d i)=l+integerM (R j))

instance branchMatchDecidable (Q : Positions) (d : DigitChoice) (R : Positions) (l : Z4) :
    Decidable (BranchMatch Q d R l) := by unfold BranchMatch; infer_instance

theorem branch_identity {q r l : Z4} {a : Bool}
    (h : q+digitVector a=l+integerM r) : proj q+(if a then (1 : ℝ) else 0) • v=proj l+H (proj r) := by
  have hp := congrArg proj h
  simpa only [proj_add,proj_integerM,proj_digitVector] using hp

theorem branch_reverse {Q R : Positions} {d : DigitChoice} {l : Z4}
    (hm : BranchMatch Q d R l) : branchAffine l '' familySet R ⊆ familySet Q := by
  rintro x ⟨y,hy,rfl⟩ i
  obtain ⟨j,hj⟩ := hm.1 i
  have hh : y-proj (R j) ∈ originalTile := hy j
  have hd := binary_step_mem (d i) hh
  have he := branch_identity hj
  change proj l+H y-proj (Q i) ∈ originalTile
  have hid : proj l+H y-proj (Q i)=digitMap (d i) (y-proj (R j)) := by
    unfold digitMap
    have hs : H (y-proj (R j))=H y-H (proj (R j)) := by simp [H,M_sub,P_sub]
    rw [hs]
    have ht : (if d i then (1 : ℝ) else 0) • v=
        proj l+H (proj (R j))-proj (Q i) := by rw [← he]; abel
    rw [ht]
    abel
  rwa [hid]

def sourceCodes (Q : Positions) (x : R4) (i : Fin 6) : Digits := chosenCode (x-proj (Q i))

def sourceDigits (Q : Positions) (x : R4) : DigitChoice := fun i => sourceCodes Q x i 0

theorem sourceCodes_value {Q : Positions} {x : R4} (hx : x ∈ familySet Q) (i : Fin 6) :
    originalCode (sourceCodes Q x i)=x-proj (Q i) := chosenCode_value (hx i)

theorem source_tail_decomposition {Q : Positions} {x : R4} (hx : x ∈ familySet Q) (i : Fin 6) :
    x=proj (Q i)+(if sourceDigits Q x i then (1 : ℝ) else 0) • v+
      H (originalCode (drop 1 (sourceCodes Q x i))) := by
  have h := code_tail_step (sourceCodes Q x i) 0
  have hz : drop 0 (sourceCodes Q x i)=sourceCodes Q x i := by funext n; simp [drop]
  rw [hz,sourceCodes_value hx i] at h
  change x-proj (Q i)=(if sourceDigits Q x i then (1 : ℝ) else 0) • v+
    H (originalCode (drop 1 (sourceCodes Q x i))) at h
  rw [add_assoc,← h]
  abel

theorem branch_forward {Q R : Positions} {l : Z4} {x : R4} (h0 : Q 0=0)
    (hx : x ∈ familySet Q) (hm : BranchMatch Q (sourceDigits Q x) R l) :
    x ∈ branchAffine l '' familySet R := by
  let y := G (x-proj l)
  have hxs : x ∈ stablePlane := originalTile_subset_plane (familySet_subset_tile h0 hx)
  have hls : proj l ∈ stablePlane := total_P _
  have hy : y ∈ stablePlane := G_mem_plane _
  have hxy : H y=x-proj l := (H_G _).trans (P_eq_self (stable_difference hxs hls))
  refine ⟨y,?_,?_⟩
  · intro j
    obtain ⟨i,hi⟩ := hm.2 j
    have hsource := source_tail_decomposition hx i
    have he := branch_identity hi
    have he' : proj (Q i)+(if sourceDigits Q x i then (1 : ℝ) else 0) • v=proj l+H (proj (R j)) := he
    rw [he'] at hsource
    have hs : y=proj (R j)+originalCode (drop 1 (sourceCodes Q x i)) := by
      apply H_injective_on_plane hy
      · change total (proj (R j)+originalCode (drop 1 (sourceCodes Q x i)))=0
        rw [total_add]
        have ht : total (proj (R j))=0 := total_P _
        rw [ht,originalCode_mem_plane,add_zero]
      · calc
          H y=x-proj l := hxy
          _=(proj l+H (proj (R j))+H (originalCode (drop 1 (sourceCodes Q x i))))-proj l :=
            congrArg (fun z : R4 => z-proj l) hsource
          _=H (proj (R j))+H (originalCode (drop 1 (sourceCodes Q x i))) := by abel
          _=H (proj (R j)+originalCode (drop 1 (sourceCodes Q x i))) := (H_add _ _).symm
    change y-proj (R j) ∈ originalTile
    rw [hs]
    simpa using binary_code_mem_tile (drop 1 (sourceCodes Q x i))
  · change proj l+H y=x
    rw [hxy]
    abel

def ValidDigits (Q : Positions) (d : DigitChoice) : Prop :=
  (∀ i j,Q i=Q j → d i=d j) ∧
  (∀ i j,carryNext (Q i-Q j) (d i) (d j) ∈ binaryCarries)

instance validDigitsDecidable (Q : Positions) (d : DigitChoice) : Decidable (ValidDigits Q d) := by
  unfold ValidDigits
  infer_instance

theorem sourceDigits_valid {Q : Positions} (hQ : ∀ i j,Q i-Q j ∈ binaryCarries)
    {x : R4} (hx : x ∈ familySet Q) : ValidDigits Q (sourceDigits Q x) := by
  constructor
  · intro i j hij
    simp only [sourceDigits,sourceCodes,hij]
  · intro i j
    have he : originalCode (sourceCodes Q x j)-originalCode (sourceCodes Q x i)=proj (Q i-Q j) := by
      rw [sourceCodes_value hx j,sourceCodes_value hx i,proj_sub]
      abel
    exact actual_binary_carry_mem (hQ i j) he 1

end RauzyN4

import RauzyN4.R148CompleteStoppingClock
import RauzyN4.R148ActualSecondMacroStoppingCompletion
import RauzyN4.R148ActualMacroPredecessorNormalization
import RauzyN4.R148ActualSecondMacroPredecessorFiltering
import RauzyN4.ColouredRefinement
import Mathlib.Tactic

/-!
UNCOMPILED_SPECIALIST_CANDIDATE

Whole intersections of arbitrary complete original stopping cells at the
SAME positive threshold.  The 19 equal-depth rows and 49 mixed admissions
below are literal frozen data.  The finite proofs reduce the ACTUAL native
128-state Edge and forced complete return words.  No frozen graph conclusion,
representative word, caller classifier, or caller topology premise is used.

The output models are genuine whole normalized intersections, with every
original infinite suffix retained through whole_pair_normal_form.  This
module classifies the whole pair; it does not assert model LPC or E1.
-/

noncomputable section
open Set

namespace RauzyN4.R148ActualStoppingPairAdmissionBridge
open OriginalStopping BinaryRuns OriginalContextCandidateGeometry
open R148CarryCoordinates R148EqualityTailData R148EqualityTailRealization
open R148AllHistoryContextSemantics R148CompleteStoppingClock
open R148ActualMacroPredecessorNormalization AffineCylinderInteriors

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

/-! The order is the literal order of equalRows and mixed.types in
four-bonacci-contact-face/h4-all-origin-stopping-pair-atlas-v1.json,
SHA256 cde2c40a78fbcaf2d3e2d099d06bd605932dd52cb990191ee4c9ea19b7d32bfb.
Equal rows store ARCHIVE CARRY coordinates.  Mixed rows store PHYSICAL
POLYNOMIAL offsets, so the adapters intentionally differ. -/

def equalArchiveCarry : Fin 19 → Z4 :=
![![-1,-1,-1,0], ![-1,-1,0,0], ![-1,0,-1,0], ![-1,0,0,0],
  ![-1,0,1,0], ![0,-1,-1,0], ![0,-1,0,0], ![0,-1,0,1],
  ![0,0,-1,0], ![0,0,0,0], ![0,0,1,0], ![0,1,0,-1],
  ![0,1,0,0], ![0,1,1,0], ![1,0,-1,0], ![1,0,0,0],
  ![1,0,1,0], ![1,1,0,0], ![1,1,1,0]]

/-- The exact native phase-00 state for each frozen equal row. -/
def equalState : Fin 19 → Fin 128 :=
![0,7,17,25,31,36,43,48,55,62,69,75,80,88,93,97,106,113,121]

def mixedPhysicalShift : Fin 28 → Z4 :=
![![-1,-3,0,1], ![-1,-1,-1,1], ![-1,-1,1,0], ![-1,1,-2,1],
  ![-1,1,0,0], ![0,0,2,-1], ![0,2,-1,0], ![0,2,1,-1],
  ![1,-2,-1,1], ![1,-2,1,0], ![1,0,-2,1], ![2,-1,0,0],
  ![2,-1,2,-1], ![2,1,-1,0], ![2,1,1,-1], ![2,3,0,-1],
  ![-1,1,2,-1], ![0,-1,-1,1], ![0,-1,1,0], ![0,1,-2,1],
  ![1,0,2,-1], ![1,2,-1,0], ![1,2,1,-1], ![2,0,-2,1],
  ![0,-2,0,1], ![0,0,-1,1], ![1,1,2,-1], ![1,3,1,-1]]

def mixedGap : Fin 28 → ℕ :=
![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,3,3,3,3]

abbrev ModelId := Fin 19 ⊕ Fin 28

def modelGap : ModelId → ℕ
  | .inl _ => 0
  | .inr i => mixedGap i

def modelOffset : ModelId → Z4
  | .inl i => toNative (equalArchiveCarry i)
  | .inr i => archivePhysicalOffset (mixedPhysicalShift i)

/-- The full original tile intersected with a full affine tile.  No finite
address sample, selected colour, or admitted-tail subset appears here. -/
def modelCarrier (m : ModelId) : Set stablePlane :=
  planeTranslate 0 ∩ normalFormHomeomorph (modelGap m) (modelOffset m) ''
    planeTranslate 0

/-- (actual 128-state index, remaining complete-word length, mixed type).
The 49 rows are the literal frozen mixed.admissions, bound to stateTable by
the exact carry and BOTH phases, not by a representative history. -/
def mixedAdmission : Fin 49 → Fin 128 × Fin 4 × Fin 28 :=
![(32,2,16),
  (49,1,0),(49,3,24),(50,1,0),
  (66,1,1),(66,2,17),(66,3,25),(67,1,1),(67,2,17),(68,1,1),
  (70,1,5),(70,2,20),(70,3,26),(73,1,2),(73,2,18),(74,1,2),
  (81,1,6),(81,2,21),
  (85,1,3),(85,2,19),(86,1,3),(86,2,19),(87,1,3),
  (89,1,7),(89,2,22),(89,3,27),(90,1,7),(90,2,22),(92,1,4),
  (98,1,11),(103,1,8),(104,1,8),(105,1,8),(107,1,12),(108,1,12),
  (111,1,9),(112,1,9),(114,1,13),
  (118,1,10),(118,2,23),(119,1,10),(119,2,23),(120,1,10),
  (122,1,14),(123,1,14),(124,1,14),(125,1,15),(126,1,15),(127,1,15)]

/-- Both actual right bits remain available at each forced LEFT bit. -/
def successors (i : Fin 128) (a : Bool) : Finset (Fin 128) :=
  Finset.univ.filter (fun k => Edge i k (a,false) ∨ Edge i k (a,true))

def forcedPost (i : Fin 128) : List Bool → Finset (Fin 128)
  | [] => {i}
  | a :: w => (successors i a).biUnion (fun k => forcedPost k w)

def completionBits (n : ℕ) : List Bool := (completion n).map Prod.fst

theorem trace_mem_forcedPost {i j : Fin 128} {w : PairWord}
    (ht : Trace i w j) : j ∈ forcedPost i (w.map Prod.fst) := by
  induction ht with
  | nil => simp [forcedPost]
  | @cons i k j a w he ht ih =>
      apply Finset.mem_biUnion.mpr
      refine ⟨k, ?_, ih⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases a with ⟨a,b⟩
      cases b
      · exact Or.inl he
      · exact Or.inr he

/-- Closed reduction of the ACTUAL 128-state transition relation and the
actual forced complete suffix.  This is the missing finite admission join,
not an appeal to JSON truth or to a finite graph's topology. -/
theorem mixed_admission_exact (j : Fin 128) (i : Fin 4) :
    (rightPhaseAt j = 0 ∧ Allowed (leftPhaseAt j) i.val ∧ 0 < i.val ∧
      (forcedPost j (completionBits i.val)).Nonempty) ↔
    ∃ r : Fin 49, (mixedAdmission r).1 = j ∧ (mixedAdmission r).2.1 = i := by
  unfold Allowed
  fin_cases j <;> fin_cases i <;> decide +kernel

/-- Every admitted frame has the advertised physical offset AND gap.
The offset equality is checked in the native integral basis. -/
theorem mixed_admission_frame_binding (r : Fin 49) :
    mixedGap (mixedAdmission r).2.2 = (mixedAdmission r).2.1.val ∧
      archivePhysicalOffset (mixedPhysicalShift (mixedAdmission r).2.2) =
        toNative (carryAt (mixedAdmission r).1) +
          wordShift (completion (mixedAdmission r).2.1.val) := by
  fin_cases r <;> decide +kernel

/-- The two actual complete-word phases at an equal-length clock are both
zero.  Exactly the 19 frozen carries cover all such native equality states. -/
theorem equal_state_binding (i : Fin 19) :
    carryAt (equalState i) = equalArchiveCarry i ∧
      leftPhaseAt (equalState i) = 0 ∧ rightPhaseAt (equalState i) = 0 := by
  fin_cases i <;> decide +kernel

theorem equal_phase_zero_state_exact (j : Fin 128) :
    (leftPhaseAt j = 0 ∧ rightPhaseAt j = 0) ↔
      ∃ i : Fin 19, equalState i = j := by
  fin_cases j <;> decide +kernel

theorem equal_phase_zero_exact (j : Fin 128) :
    (leftPhaseAt j = 0 ∧ rightPhaseAt j = 0) →
      ∃ i : Fin 19, carryAt j = equalArchiveCarry i := by
  intro hphase
  obtain ⟨i, hi⟩ := (equal_phase_zero_state_exact j).mp hphase
  exact ⟨i, hi ▸ (equal_state_binding i).1⟩

private theorem nativeState_injective : Function.Injective nativeState := by
  have h : ∀ i j : Fin 128, nativeState i = nativeState j → i = j := by
    decide +kernel
  exact h

private theorem integerM_add_local (u v : Z4) :
    integerM (u+v) = integerM u+integerM v := by
  ext i
  fin_cases i <;> simp [integerM, mass] <;> ring

private theorem integerM_sub_local (u v : Z4) :
    integerM (u-v) = integerM u-integerM v := by
  ext i
  fin_cases i <;> simp [integerM, mass] <;> ring

private theorem integerM_iterate_add_local (n : ℕ) (u v : Z4) :
    (integerM^[n]) (u+v) = (integerM^[n]) u+(integerM^[n]) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, integerM_add_local,
        Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem inverse_iterate_integerM (n : ℕ) (q : Z4) :
    (inverseIntegerM^[n]) ((integerM^[n]) q) = q := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply' integerM,
        Function.iterate_succ_apply inverseIntegerM,
        inverseIntegerM_integerM, ih]

private theorem integerM_carry_balance (q : Z4) (a b : Bool) :
    integerM (carryNext q a b) = q+digitVector a-digitVector b := by
  have h : q+digitVector a = digitVector b+integerM (carryNext q a b) := by
    simpa only [sub_zero, zero_add] using Coloured.integer_child_identity q 0 a b
  apply eq_sub_iff_add_eq.mpr
  exact (add_comm _ _).trans h.symm

/-- Integral, not merely projected, carry balance for an arbitrary complete
two-tape history.  Its sign is LONG left minus SHORT right. -/
theorem wordCarry_integer_balance (q : Z4) (w : PairWord) :
    (integerM^[w.length]) (wordCarry q w) =
      q+wordShift (leftWord w)-wordShift (rightWord w) := by
  induction w generalizing q with
  | nil => simp [wordCarry, leftWord, rightWord, wordShift]
  | cons a w ih =>
      rw [List.length_cons, wordCarry, Function.iterate_succ_apply', ih,
        integerM_sub_local, integerM_add_local, integerM_carry_balance]
      simp only [leftWord, rightWord, List.map_cons, wordShift]
      abel

theorem wordShift_append (u v : PairWord) :
    wordShift (u++v) = wordShift u+(integerM^[u.length]) (wordShift v) := by
  induction u with
  | nil => simp [wordShift]
  | cons a u ih =>
      simp only [List.cons_append, wordShift, ih, integerM_add_local,
        List.length_cons, Function.iterate_succ_apply']
      abel

private theorem leftWord_pairPrefixAt (d e : Digits) (m n : ℕ) :
    leftWord (pairPrefixAt d e m n) = rightWord (pairPrefixAt e d m n) := by
  simp [leftWord, rightWord, pairPrefixAt, List.map_ofFn, Function.comp_def]

private theorem completion_diagonal (n : ℕ) : DiagonalWord (completion n) := by
  by_cases hn : n = 0
  · simp [hn, DiagonalWord]
  · rw [completion, if_neg hn]
    exact returnWord_diagonal _

/-- A genuine actual cut frame: both entire legal addresses, their original
tails, the exact context, the true prefix Trace, and the complete forced
suffix Trace are part of the theorem's OUTPUT. -/
structure ActualPairClock (short long : Blocks) where
  leftTail : Digits
  rightTail : Digits
  state : Fin 128
  finish : Fin 128
  gap : Fin 4
  leftLegal : Admissible (prefixRight (word long) leftTail)
  rightLegal : Admissible (prefixRight (word short) rightTail)
  sameCode : originalCode (prefixRight (word long) leftTail) =
    originalCode (prefixRight (word short) rightTail)
  gapSpec : gap.val = (word long).length-(word short).length
  stateSpec : nativeState state = actualState
    (prefixRight (word long) leftTail) (prefixRight (word short) rightTail)
    (word short).length
  context :
    (state, R148BoundaryObserver.leftRun (List.ofFn (fun k : Fin (word short).length =>
      prefixRight (word short) rightTail k.val))) ∈
    actualContext (List.ofFn (fun k : Fin (word short).length =>
      prefixRight (word long) leftTail k.val))
  prefixTrace : Trace zeroStateId
    (pairPrefixAt (prefixRight (word long) leftTail)
      (prefixRight (word short) rightTail) 0 (word short).length) state
  suffixTrace : Trace state
    (pairPrefixAt (prefixRight (word long) leftTail)
      (prefixRight (word short) rightTail) (word short).length gap.val) finish
  suffixLeft : leftWord
    (pairPrefixAt (prefixRight (word long) leftTail)
      (prefixRight (word short) rightTail) (word short).length gap.val) = completion gap.val
  shortPrefix : rightWord
    (pairPrefixAt (prefixRight (word long) leftTail)
      (prefixRight (word short) rightTail) 0 (word short).length) = word short
  longPrefix : leftWord
    (pairPrefixAt (prefixRight (word long) leftTail)
      (prefixRight (word short) rightTail) 0 (word short).length) =
    (word long).take (word short).length
  longCompletion : word long = (word long).take (word short).length ++ completion gap.val
  rightZero : rightPhaseAt state = 0
  allowed : Allowed (leftPhaseAt state) gap.val
  offset : normalizedOffset (word short) (word long) =
    toNative (carryAt state)+wordShift (completion gap.val)

/-- Sorting two cells at one positive stopping layer makes BOTH genuine
sources stopping cells at the SHORT COMPLETE WORD clock.  The proof uses
the original previous-endpoint inequality; no equal-length substitution
or representative-address assumption occurs. -/
theorem same_threshold_sources_in_short_hitStar
    {q : ℕ} (hq : 0 < q) (short long : Blocks)
    (hs : StopsAt q short) (hl : StopsAt q long)
    (hlen : (word short).length ≤ (word long).length)
    (x : stablePlane) (hx : x ∈ planeCell short ∩ planeCell long) :
    0 < (word short).length ∧
      short ∈ hitStar (word short).length x ∧
      long ∈ hitStar (word short).length x := by
  have hk : 0 < (word short).length := hq.trans_le hs.length_lower
  have hsk : StopsAt (word short).length short :=
    R148ActualSecondMacroStoppingCompletion.stopsAt_mono hs hs.length_lower le_rfl
  have hlk : StopsAt (word short).length long :=
    R148ActualSecondMacroStoppingCompletion.stopsAt_mono hl hs.length_lower hlen
  refine ⟨hk, ?_, ?_⟩
  · exact (mem_hitStar _ x short).mpr
      ⟨(mem_stoppingWords _ short).mpr hsk, hx.1⟩
  · exact (mem_hitStar _ x long).mpr
      ⟨(mem_stoppingWords _ long).mpr hlk, hx.2⟩

/-- Direct consumption of the accepted arbitrary source/context-completion
bridge at this genuine short clock.  The returned source is the entire
long stopping cell, including every alias in the hit-star domain. -/
theorem short_clock_long_source_context_completion
    {q : ℕ} (hq : 0 < q) (short long : Blocks)
    (hs : StopsAt q short) (hl : StopsAt q long)
    (hlen : (word short).length ≤ (word long).length)
    (x : stablePlane) (hx : x ∈ planeCell short ∩ planeCell long)
    (d : Digits) (hd : Admissible d) (hxd : originalCode d = (x : R4)) :
    ∃ (e : Digits) (j : Fin 128) (i : Fin 4),
      Admissible e ∧ originalCode e = (x : R4) ∧
      (j, R148BoundaryObserver.leftRun
        (List.ofFn (fun k : Fin (word short).length => e k.val))) ∈
        actualContext (List.ofFn (fun k : Fin (word short).length => d k.val)) ∧
      nativeState j = actualState d e (word short).length ∧
      Allowed (rightPhaseAt j) i.val ∧
      word long = rightWord (pairPrefixAt d e 0 (word short).length) ++
        completion i.val ∧
      StopsAt (word short).length long ∧
      (word long).length = (word short).length+i.val := by
  obtain ⟨hk, _, hlong⟩ :=
    same_threshold_sources_in_short_hitStar hq short long hs hl hlen x hx
  exact hitStar_source_context_completion (word short).length hk x d hd hxd long hlong

/-- The nonempty pair supplies an actual context and coherent native Trace
at EVERY original clock.  The forced suffix length is the actual difference
of complete word lengths.  All fields above are proved here. -/
theorem ordered_nonempty_pair_clock
    {q : ℕ} (hq : 0 < q) (short long : Blocks)
    (hs : StopsAt q short) (hl : StopsAt q long)
    (hlen : (word short).length ≤ (word long).length)
    (hcontact : (planeCell short ∩ planeCell long).Nonempty) :
    Nonempty (ActualPairClock short long) := by
  obtain ⟨x, hxs, hxl⟩ := hcontact
  obtain ⟨rightTail, he, hxe⟩ := hxs
  obtain ⟨leftTail, hd, hxd⟩ := hxl
  let d : Digits := prefixRight (word long) leftTail
  let e : Digits := prefixRight (word short) rightTail
  let k : ℕ := (word short).length
  have hcode : originalCode d = originalCode e := hxd.trans hxe.symm
  have hk : 0 < k := hq.trans_le hs.length_lower
  have hlk : StopsAt k long :=
    R148ActualSecondMacroStoppingCompletion.stopsAt_mono hl hs.length_lower hlen
  obtain ⟨hcompletion, hallowed, hbound, _, _⟩ :=
    stopsAt_complete_clock hlk hk d leftTail hd rfl
  let i : Fin 4 := ⟨(word long).length-k, by omega⟩
  have hcompletion' : word long = (word long).take k ++ completion i.val := hcompletion
  have htakeLength : ((word long).take k).length = k := by
    rw [List.length_take]
    exact Nat.min_eq_left hlen

  obtain ⟨j, hjcontext, hjstate⟩ := actual_equal_prefix_context hd he hcode k
  obtain ⟨s, hs0, hsstate, hstep⟩ := actual_equality_indexed_path hd he hcode
  have hsj : s k = j := nativeState_injective ((hsstate k).trans hjstate.symm)
  have hprefix : Trace zeroStateId (pairPrefixAt d e 0 k) j := by
    simpa only [hs0, Nat.zero_add, hsj] using
      trace_of_indexed_path s d e hstep 0 k
  have hsuffix : Trace j (pairPrefixAt d e k i.val) (s (k+i.val)) := by
    simpa only [hsj] using trace_of_indexed_path s d e hstep k i.val
  have hright : rightPhaseAt j = phaseRun e k :=
    congrArg NativeState.rightPhase hjstate
  have hleft : leftPhaseAt j = phaseRun d k :=
    congrArg NativeState.leftPhase hjstate
  have hrightZero : rightPhaseAt j = 0 :=
    hright.trans (phaseRun_complete_word short rightTail)
  have hallowed' : Allowed (leftPhaseAt j) i.val := by
    rw [hleft]
    exact hallowed
  have hshortPrefix : rightWord (pairPrefixAt d e 0 k) = word short := by
    have h := rightWord_actual_prefix_eq_take (word short) (word_diagonal short)
      d rightTail k le_rfl
    simpa only [e, k, List.take_length] using h
  have hlongPrefix : leftWord (pairPrefixAt d e 0 k) = (word long).take k := by
    rw [leftWord_pairPrefixAt]
    exact rightWord_actual_prefix_eq_take (word long) (word_diagonal long)
      e leftTail k hlen
  have hdropped : drop k d = prefixRight (completion i.val) leftTail := by
    change drop k (prefixRight (word long) leftTail) = _
    rw [hcompletion', prefixRight_append]
    simpa only [htakeLength] using
      drop_prefixRight ((word long).take k) (prefixRight (completion i.val) leftTail)
  have hsuffixLeft : leftWord (pairPrefixAt d e k i.val) = completion i.val := by
    rw [leftWord_pairPrefixAt, pairPrefixAt_drop, hdropped]
    have h := rightWord_actual_prefix_eq_take (completion i.val)
      (completion_diagonal i.val) (drop k e) leftTail i.val
      (by rw [completion_length])
    have ht : (completion i.val).take i.val = completion i.val :=
      List.take_of_length_le (by rw [completion_length])
    simpa only [ht] using h

  have hz : toNative (carryAt zeroStateId) = 0 := by decide +kernel
  have hcarry : wordCarry 0 (pairPrefixAt d e 0 k) = toNative (carryAt j) := by
    simpa only [hz] using trace_native_carry hprefix
  have hprefixLength : (pairPrefixAt d e 0 k).length = k := by simp [pairPrefixAt]
  have hbalance : (integerM^[k]) (toNative (carryAt j)) =
      wordShift ((word long).take k)-wordShift (word short) := by
    have h := wordCarry_integer_balance 0 (pairPrefixAt d e 0 k)
    simpa only [hcarry, hprefixLength, hlongPrefix, hshortPrefix, zero_add] using h
  have htotal : wordShift (word long)-wordShift (word short) =
      (integerM^[k]) (toNative (carryAt j)+wordShift (completion i.val)) := by
    rw [hcompletion', wordShift_append, htakeLength, integerM_iterate_add_local,
      hbalance]
    abel
  have hoffset : normalizedOffset (word short) (word long) =
      toNative (carryAt j)+wordShift (completion i.val) := by
    unfold normalizedOffset
    change (inverseIntegerM^[k]) (wordShift (word long)-wordShift (word short)) = _
    rw [htotal, inverse_iterate_integerM]
  exact ⟨{
    leftTail := leftTail, rightTail := rightTail, state := j,
    finish := s (k+i.val), gap := i,
    leftLegal := hd, rightLegal := he, sameCode := hcode, gapSpec := rfl,
    stateSpec := hjstate, context := hjcontext, prefixTrace := hprefix,
    suffixTrace := hsuffix, suffixLeft := hsuffixLeft,
    shortPrefix := hshortPrefix, longPrefix := hlongPrefix,
    longCompletion := hcompletion', rightZero := hrightZero,
    allowed := hallowed', offset := hoffset }⟩

/-- The admitted model is derived from the frame's actual phases and actual
forced-suffix Trace.  No admission certificate is requested from a caller. -/
theorem actual_clock_model {short long : Blocks} (f : ActualPairClock short long) :
    ∃ m : ModelId, modelGap m = f.gap.val ∧
      modelOffset m = toNative (carryAt f.state)+wordShift (completion f.gap.val) := by
  by_cases hz : f.gap.val = 0
  · have hleftZero : leftPhaseAt f.state = 0 := by
      rcases f.allowed with hdone | hmore
      · exact hdone.1
      · have hp := hmore.2.1
        omega
    obtain ⟨r, hr⟩ := equal_phase_zero_exact f.state ⟨hleftZero, f.rightZero⟩
    refine ⟨.inl r, hz.symm, ?_⟩
    simp only [modelOffset, hr, hz, completion_zero, wordShift, add_zero]
  · have hpositive : 0 < f.gap.val := by omega
    have hbits :
        (pairPrefixAt (prefixRight (word long) f.leftTail)
          (prefixRight (word short) f.rightTail) (word short).length f.gap.val).map
            Prod.fst = completionBits f.gap.val := by
      have h := congrArg (fun w : PairWord => w.map Prod.fst) f.suffixLeft
      simpa only [leftWord, List.map_map, completionBits, Function.comp_def] using h
    have hpost : (forcedPost f.state (completionBits f.gap.val)).Nonempty := by
      refine ⟨f.finish, ?_⟩
      have h := trace_mem_forcedPost f.suffixTrace
      simpa only [hbits] using h
    obtain ⟨r, hrstate, hrgap⟩ := (mixed_admission_exact f.state f.gap).mp
      ⟨f.rightZero, f.allowed, hpositive, hpost⟩
    have hb := mixed_admission_frame_binding r
    rw [hrstate, hrgap] at hb
    exact ⟨.inr (mixedAdmission r).2.2, hb⟩

/-- Both inclusions are inherited from the accepted whole-cell normal form.
This theorem is about every original suffix of both complete cells. -/
theorem whole_pair_eq_model_image (short long : Blocks)
    (hlen : (word short).length ≤ (word long).length) (m : ModelId)
    (hgap : modelGap m = (word long).length-(word short).length)
    (hoffset : normalizedOffset (word short) (word long) = modelOffset m) :
    planeCell short ∩ planeCell long =
      wordHomeomorph (word short) '' modelCarrier m := by
  rw [whole_pair_normal_form short long hlen]
  unfold normalizedCell modelCarrier
  rw [← hgap, hoffset]

/-- Whole classification at an arbitrary positive ORIGINAL stopping threshold,
with a proved short/long ordering.  This is 19+28 models for the entire
predicate domain; P12 and the 61 literal endpoint words are not premises. -/
theorem ordered_stopping_pair_whole_classification
    {q : ℕ} (hq : 0 < q) (short long : Blocks)
    (hs : StopsAt q short) (hl : StopsAt q long)
    (hlen : (word short).length ≤ (word long).length) :
    planeCell short ∩ planeCell long = ∅ ∨
      ∃ m : ModelId,
        modelGap m = (word long).length-(word short).length ∧
        normalizedOffset (word short) (word long) = modelOffset m ∧
        planeCell short ∩ planeCell long =
          wordHomeomorph (word short) '' modelCarrier m := by
  by_cases hcontact : (planeCell short ∩ planeCell long).Nonempty
  · obtain ⟨f⟩ := ordered_nonempty_pair_clock hq short long hs hl hlen hcontact
    obtain ⟨m, hmGap, hmOffset⟩ := actual_clock_model f
    have hgap := hmGap.trans f.gapSpec
    have hoffset := f.offset.trans hmOffset.symm
    exact Or.inr ⟨m, hgap, hoffset,
      whole_pair_eq_model_image short long hlen m hgap hoffset⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hcontact)

/-- The unordered actual whole pair, with its ordering and exact normalization
recorded in the result.  An empty intersection has its own whole-set branch. -/
def WholePairClassified (b c : Blocks) : Prop :=
  planeCell b ∩ planeCell c = ∅ ∨
    ∃ (short long : Blocks) (m : ModelId),
      ((short = b ∧ long = c) ∨ (short = c ∧ long = b)) ∧
      (word short).length ≤ (word long).length ∧
      modelGap m = (word long).length-(word short).length ∧
      normalizedOffset (word short) (word long) = modelOffset m ∧
      planeCell b ∩ planeCell c = wordHomeomorph (word short) '' modelCarrier m

theorem positive_threshold_stopping_pair_whole_classified
    {q : ℕ} (hq : 0 < q) (b c : Blocks)
    (hb : StopsAt q b) (hc : StopsAt q c) : WholePairClassified b c := by
  by_cases hlen : (word b).length ≤ (word c).length
  · rcases ordered_stopping_pair_whole_classification hq b c hb hc hlen with
      hempty | ⟨m, hgap, hoffset, hwhole⟩
    · exact Or.inl hempty
    · exact Or.inr ⟨b, c, m, Or.inl ⟨rfl,rfl⟩, hlen, hgap, hoffset, hwhole⟩
  · have hreverse : (word c).length ≤ (word b).length := by omega
    rcases ordered_stopping_pair_whole_classification hq c b hc hb hreverse with
      hempty | ⟨m, hgap, hoffset, hwhole⟩
    · exact Or.inl (by simpa only [Set.inter_comm] using hempty)
    · exact Or.inr ⟨c, b, m, Or.inr ⟨rfl,rfl⟩, hreverse, hgap, hoffset,
        by simpa only [Set.inter_comm] using hwhole⟩

/-- ALL original stopping thresholds.  At threshold zero both complete
words are actually empty, so the diagonal frozen model applies directly.
Every positive threshold uses the genuine clock/Trace admission proof. -/
theorem all_threshold_stopping_pair_whole_classified
    (q : ℕ) (b c : Blocks) (hb : StopsAt q b) (hc : StopsAt q c) :
    WholePairClassified b c := by
  by_cases hq : q = 0
  · subst q
    have hb0 : b = [] := hb.empty_iff.mpr rfl
    have hc0 : c = [] := hc.empty_iff.mpr rfl
    subst b
    subst c
    have hgap : modelGap (.inl (9 : Fin 19)) =
        (word ([] : Blocks)).length-(word ([] : Blocks)).length := rfl
    have hoffset : normalizedOffset (word ([] : Blocks)) (word ([] : Blocks)) =
        modelOffset (.inl (9 : Fin 19)) := by decide +kernel
    exact Or.inr ⟨[], [], .inl 9, Or.inl ⟨rfl,rfl⟩, le_rfl, hgap, hoffset,
      whole_pair_eq_model_image [] [] le_rfl (.inl 9) hgap hoffset⟩
  · exact positive_threshold_stopping_pair_whole_classified (by omega) b c hb hc

/-- Quantifies over any complete safe/old/order/tail predicate on the genuine
stopping layer.  Additional restrictions select members of the proven whole
domain; they supply neither geometry nor a finite membership table. -/
theorem all_stopping_predicate_old_pairs_whole_classified
    (q : ℕ) (P : Blocks → Prop) (b c : Blocks)
    (hb : StopsAt q b ∧ P b) (hc : StopsAt q c ∧ P c) :
    WholePairClassified b c :=
  all_threshold_stopping_pair_whole_classified q b c hb.1 hc.1

/-- The existing FULL actual second predecessor predicate, including every
safe/old/order-tail member.  Neither contact with Ci, twelve-old membership,
nor membership in the literal61 endpoint profile is required. -/
theorem actualSecondPredecessorDomain_old_pair_whole_classified
    (b c : Blocks)
    (hb : b ∈ R148ActualSecondMacroPredecessorFiltering.actualSecondPredecessorDomain)
    (hc : c ∈ R148ActualSecondMacroPredecessorFiltering.actualSecondPredecessorDomain) :
    WholePairClassified b c :=
  all_threshold_stopping_pair_whole_classified 15 b c hb.1 hc.1

end RauzyN4.R148ActualStoppingPairAdmissionBridge

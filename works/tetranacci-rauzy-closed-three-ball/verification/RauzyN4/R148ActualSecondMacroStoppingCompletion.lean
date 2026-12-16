import RauzyN4.R148CompleteStoppingClock
import RauzyN4.R148EqualityTailRealization
import Mathlib.Tactic

/-!
  Actual stopping completion at the length-14 cut.

  The frozen tail `1^count 0` is represented here by an actual diagonal
  `returnWord count`.  The bridge keeps the complete `OriginalStopping`
  block semantics visible.  In particular, phase zero at the cut is treated
  by appending a new complete block; it is never fed to `Allowed` with a
  positive completion index.  Positive phase uses the existing
  `trace_completion_realized` theorem and the actual `stopsAt_complete_clock`
  clock.

  This file is a semantic completion bridge only.  It contains no endpoint
  crosswalk, boundary `wholeSafe`, or frozen-table premise.
-/

noncomputable section
open Set

namespace RauzyN4.R148ActualSecondMacroStoppingCompletion

open OriginalStopping
open BinaryRuns
open R148EqualityTailData
open R148EqualityTailRealization
open R148CompleteStoppingClock
open OriginalContextCandidateGeometry

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- The diagonal pair spelling of the frozen binary tail `1^count 0`. -/
def returnTail (count : ℕ) : PairWord :=
  List.replicate count (true, true) ++ [(false, false)]

/-- The right-bit spelling used by the frozen endpoint language. -/
def rightReturnTail (count : ℕ) : List Bool :=
  List.replicate count true ++ [false]

/-- The zero continuation used to read the phase of a finite complete word. -/
def zeroDigits : Digits := fun _ => false

theorem zeroDigits_admissible : Admissible zeroDigits := by
  intro n h0 h1 h2
  simp [zeroDigits] at h0

theorem word_zero_tail_admissible (blocks : Blocks) :
    Admissible (prefixRight (word blocks) zeroDigits) := by
  exact word_prefix_admissible blocks zeroDigits_admissible

@[simp] theorem returnTail_length (count : ℕ) :
    (returnTail count).length = count + 1 := by
  simp [returnTail]

@[simp] theorem rightReturnTail_length (count : ℕ) :
    (rightReturnTail count).length = count + 1 := by
  simp [rightReturnTail]

@[simp] theorem returnTail_rightBits (count : ℕ) :
    (returnTail count).map Prod.snd = rightReturnTail count := by
  simp [returnTail, rightReturnTail]

/-- `returnWord count` is exactly `1^count 0`, with both pair bits present. -/
theorem returnWord_eq_returnTail (count : ℕ) :
    returnWord count = returnTail count := by
  have h := returnWord_add count 0
  simpa [returnTail, returnWord] using h

/-- The complete-clock spelling of a positive completion index. -/
theorem completion_succ_eq_returnTail (count : ℕ) :
    completion (count + 1) = returnTail count := by
  rw [completion_of_pos (by omega)]
  simpa [returnTail, returnWord_eq_returnTail, Nat.add_sub_cancel]

/-- Raising a genuine stopping threshold while staying inside the same word. -/
theorem stopsAt_mono
    {n m : ℕ} {blocks : Blocks}
    (hs : StopsAt n blocks) (hnm : n ≤ m)
    (hm : m ≤ (word blocks).length) :
    StopsAt m blocks := by
  refine ⟨hm, ?_, ?_⟩
  · constructor
    · intro hb
      have hn0 : n = 0 := hs.empty_iff.mp hb
      simp [hb] at hm
      omega
    · intro hm0
      apply hs.empty_iff.mpr
      omega
  · intro hb
    exact (hs.previous_lt hb).trans_le hnm

/-- A complete block whose prefix has length `n` becomes a `StopsAt (n+1)`
    word after appending one actual return block.  This is the phase-zero
    branch at a cut: the fresh block may have any actual colour `count < 4`.
-/
theorem append_new_return_stopsAt_succ
    {n : ℕ} {blocks : Blocks} (hs : StopsAt n blocks)
    (hn : 0 < n) (hlen : (word blocks).length = n)
    (count : ℕ) (hcount : count < 4) :
    StopsAt (n + 1) (blocks ++ [⟨count, hcount⟩]) ∧
      word (blocks ++ [⟨count, hcount⟩]) =
        word blocks ++ returnTail count ∧
      (word (blocks ++ [⟨count, hcount⟩])).length = n + count + 1 := by
  have hb : blocks ≠ [] := by
    intro hnil
    have hz := hs.empty_iff.mp hnil
    omega
  have hbc : blocks ++ [⟨count, hcount⟩] ≠ [] := by simp
  have hdrop : (blocks ++ [(⟨count, hcount⟩ : Fin 4)]).dropLast = blocks := by
    rw [List.dropLast_append_of_ne_nil (by simp)]
    simp
  have hword :
      word (blocks ++ [⟨count, hcount⟩]) =
        word blocks ++ returnTail count := by
    rw [word_append]
    simp only [word, List.append_nil]
    exact congrArg (fun u => word blocks ++ u)
      (returnWord_eq_returnTail count)
  have hlength :
      (word (blocks ++ [⟨count, hcount⟩])).length = n + count + 1 := by
    rw [hword, List.length_append, hlen, returnTail_length]
    omega
  have hstop : StopsAt (n + 1) (blocks ++ [⟨count, hcount⟩]) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hlength]
      omega
    · constructor
      · intro hnil
        exact False.elim (hbc hnil)
      · intro hz
        omega
    · intro _
      rw [hdrop, hlen]
      omega
  exact ⟨hstop, hword, hlength⟩

/-- The finite right tape is literally the complete word followed by zeros. -/
theorem wordDigits_eq_prefixRight_zero (w : PairWord) :
    wordDigits w = prefixRight w (fun _ => false) := by
  induction w with
  | nil =>
      funext n
      rfl
  | cons a w ih =>
      funext n
      cases n with
      | zero => rfl
      | succ n =>
          simp only [wordDigits, prefixRight, cons_succ]
          exact congrFun ih n

/-- At a cut strictly inside a complete word, the phase is independent of the
    continuation.  `wordDigits` is the actual right-bit prefix followed by
    zeros; the proof uses the three bits inspected by `phaseWindow`.
-/
theorem phaseRun_wordDigits_eq_prefixRight
    {blocks : Blocks} (tail : Digits)
    (h14 : 14 < (word blocks).length) :
    phaseRun (wordDigits (word blocks)) 14 =
      phaseRun (prefixRight (word blocks) tail) 14 := by
  have h13 : 13 < (word blocks).length := by omega
  have h12 : 12 < (word blocks).length := by omega
  have h11 : 11 < (word blocks).length := by omega
  change
    (if wordDigits (word blocks) 13 then
        if wordDigits (word blocks) 12 then
          if wordDigits (word blocks) 11 then 3 else 2
        else 1
      else 0) =
      (if prefixRight (word blocks) tail 13 then
        if prefixRight (word blocks) tail 12 then
          if prefixRight (word blocks) tail 11 then 3 else 2
        else 1
      else 0)
  rw [← wordDigits_at_lt (word blocks) tail h13,
    ← wordDigits_at_lt (word blocks) tail h12,
    ← wordDigits_at_lt (word blocks) tail h11]

/-- The phase carrier used by the cut-14 source is the phase of the actual
    complete word's right tape. -/
def cut14Phase (blocks : Blocks) : Fin 4 :=
  phaseRun (wordDigits (word blocks)) 14

/-- The same phase identity with the canonical zero continuation. -/
theorem phaseRun_wordDigits_eq_prefixRight_zero
    {blocks : Blocks} (h14 : 14 < (word blocks).length) :
    cut14Phase blocks = phaseRun (prefixRight (word blocks) zeroDigits) 14 := by
  exact phaseRun_wordDigits_eq_prefixRight zeroDigits h14

@[simp] theorem cut14Phase_eq_prefixRight
    {blocks : Blocks} {tail : Digits}
    (h14 : 14 < (word blocks).length) :
    cut14Phase blocks = phaseRun (prefixRight (word blocks) tail) 14 := by
  exact phaseRun_wordDigits_eq_prefixRight tail h14

/-- Raising the threshold is a direct `StopsAt` construction once the
    previous complete endpoint is known to lie before 14. -/
theorem stopsAt14_of_dropLast_lt
    {blocks : Blocks} (hs15 : StopsAt 15 blocks)
    (hprev : (word blocks.dropLast).length < 14) :
    StopsAt 14 blocks := by
  have hlen := hs15.length_lower
  refine ⟨?_, ?_, fun _ => hprev⟩
  · omega
  · constructor
    · intro hb
      have hz := hs15.empty_iff.mp hb
      omega
    · intro hz
      apply hs15.empty_iff.mpr
      omega

/-- A positive actual phase at cut 14 forces the last complete endpoint to
    be strictly before 14.  If that endpoint were exactly 14, the
    `word_dropLast_decomposition` seam and `phaseRun_complete_word` would
    reset the phase to zero. -/
theorem stopsAt15_positive_phase_implies_stopsAt14
    {blocks : Blocks} (hs15 : StopsAt 15 blocks)
    (hphase : 0 < (cut14Phase blocks).val) :
    StopsAt 14 blocks := by
  have hlen : 15 ≤ (word blocks).length := hs15.length_lower
  have h14strict : 14 < (word blocks).length := by omega
  have hb : blocks ≠ [] := by
    intro hnil
    have hz := hs15.empty_iff.mp hnil
    omega
  have hprev : (word blocks.dropLast).length < 15 :=
    hs15.previous_lt hb
  have hprev_le : (word blocks.dropLast).length ≤ 14 := by omega
  have hcut : cut14Phase blocks =
      phaseRun (prefixRight (word blocks) zeroDigits) 14 :=
    phaseRun_wordDigits_eq_prefixRight_zero h14strict
  have hprev_lt : (word blocks.dropLast).length < 14 := by
    by_contra hnot
    have heq : (word blocks.dropLast).length = 14 := by omega
    have hdecomp := word_dropLast_decomposition blocks hb
    have hprefix :
        prefixRight (word blocks) zeroDigits =
          prefixRight (word blocks.dropLast)
            (prefixRight (returnWord (blocks.getLast hb).val) zeroDigits) := by
      rw [hdecomp, prefixRight_append]
    have hzero :
        phaseRun (prefixRight (word blocks.dropLast)
          (prefixRight (returnWord (blocks.getLast hb).val) zeroDigits))
          14 = 0 := by
      have hzero' := phaseRun_complete_word blocks.dropLast
        (prefixRight (returnWord (blocks.getLast hb).val) zeroDigits)
      rw [← heq]
      exact hzero'
    have hcutzero : cut14Phase blocks = 0 := by
      rw [hcut, hprefix]
      exact hzero
    have hcutzero' := congrArg Fin.val hcutzero
    omega
  exact stopsAt14_of_dropLast_lt hs15 hprev_lt

/-- The direct actual completion at phase zero.  It starts a fresh complete
    block, so its result is `StopsAt 15` even when the new block has length
    two, three, or four. -/
theorem phase_zero_fresh_block
    {blocks : Blocks} (hs : StopsAt 14 blocks)
    (hword : (word blocks).length = 14)
    (count : ℕ) (hcount : count < 4) :
    ∃ blocks' : Blocks,
      StopsAt 15 blocks' ∧
      word blocks' = word blocks ++ returnTail count ∧
      (word blocks').length = 15 + count := by
  obtain ⟨hs', hword', hlen'⟩ :=
    append_new_return_stopsAt_succ hs (by omega) hword count hcount
  refine ⟨blocks ++ [⟨count, hcount⟩], ?_, hword', ?_⟩
  · simpa using hs'
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlen'

/-- Positive phase completion at cut 14.  The strict inequality is exactly
    `count + rightRun < 4`; the completion index is `count+1`. -/
theorem positive_phase_completion
    {j : Fin 128} {w : PairWord}
    (ht : Trace zeroStateId w j) (hw : w.length = 14)
    {rightRun : Fin 4}
    (hphase : rightPhaseAt j = rightRun)
    (count : ℕ) (hcount : count + rightRun.val < 4)
    (hpos : 0 < rightRun.val) :
    ∃ blocks : Blocks,
      StopsAt 14 blocks ∧
      word blocks = rightWord w ++ returnTail count ∧
      (word blocks).length = 15 + count ∧
      StopsAt 15 blocks := by
  have hi : Allowed (rightPhaseAt j) (count + 1) := by
    rw [hphase]
    right
    refine ⟨hpos, by omega, ?_⟩
    omega
  obtain ⟨blocks, hstop, hword, hlen⟩ :=
    trace_completion_realized ht (by omega) (count + 1) hi
  have hword' : word blocks = rightWord w ++ returnTail count := by
    rw [hword, completion_succ_eq_returnTail]
  have hlen' : (word blocks).length = 15 + count := by
    rw [hlen, hw]
    omega
  have hstop14 : StopsAt 14 blocks := by
    simpa only [hw] using hstop
  have hstop15 : StopsAt 15 blocks := by
    apply stopsAt_mono hstop14 (by omega)
    omega
  exact ⟨blocks, hstop14, hword', hlen', hstop15⟩

/-- Uniform forward completion from a real cut trace.  The `rightRun = 0`
    branch explicitly starts a new complete block; the positive branch uses
    the actual clock at the old threshold and then promotes it to threshold
    15. -/
theorem trace_cut14_completion
    {j : Fin 128} {w : PairWord}
    (ht : Trace zeroStateId w j) (hw : w.length = 14)
    (rightRun : Fin 4)
    (hphase : rightPhaseAt j = rightRun)
    (count : ℕ) (hcount : count + rightRun.val < 4) :
    ∃ blocks : Blocks,
      StopsAt 15 blocks ∧
      word blocks = rightWord w ++ returnTail count ∧
      (word blocks).length = 15 + count := by
  by_cases hz : rightRun.val = 0
  · have hrzero : rightRun = 0 := by
      apply Fin.ext
      exact hz
    have hzero : rightPhaseAt j = 0 := hphase.trans hrzero
    obtain ⟨blocks, hstop, hword, hlen⟩ :=
      trace_completion_realized ht (by omega) 0 (by
        left
        exact ⟨hzero, rfl⟩)
    have hword14 : word blocks = rightWord w := by
      simpa [completion_zero] using hword
    have hlen14 : (word blocks).length = 14 := by
      simpa [hw] using hlen
    have hstop14 : StopsAt 14 blocks := by
      simpa only [hw] using hstop
    obtain ⟨blocks', hs15, hword', hlen'⟩ :=
      phase_zero_fresh_block hstop14 hlen14 count (by omega)
    refine ⟨blocks', hs15, ?_, ?_⟩
    · rw [hword', hword14]
    · simpa [hlen', Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · have hpos : 0 < rightRun.val := by omega
    obtain ⟨blocks, _, hword, hlen, hs15⟩ :=
      positive_phase_completion ht hw hphase count hcount hpos
    exact ⟨blocks, hs15, hword, hlen⟩

/-- The pair-word conclusion also exposes the exact frozen right-bit tail. -/
theorem trace_cut14_completion_rightBits
    {j : Fin 128} {w : PairWord}
    (ht : Trace zeroStateId w j) (hw : w.length = 14)
    (rightRun : Fin 4) (hphase : rightPhaseAt j = rightRun)
    (count : ℕ) (hcount : count + rightRun.val < 4) :
    ∃ blocks : Blocks,
      StopsAt 15 blocks ∧
      (word blocks).map Prod.snd =
        (rightWord w).map Prod.snd ++ rightReturnTail count ∧
      (word blocks).length = 15 + count := by
  obtain ⟨blocks, hs, hword, hlen⟩ :=
    trace_cut14_completion ht hw rightRun hphase count hcount
  refine ⟨blocks, hs, ?_, hlen⟩
  rw [hword, List.map_append, returnTail_rightBits]

/-- Every actual `StopsAt 15` word has an actual cut-14 return tail.
    Positive phase uses the newly proved `StopsAt 14` bridge and the existing
    completion clock.  Phase zero is the fresh-boundary case: the previous
    endpoint is forced to be exactly 14, and the final block is exposed by
    `word_dropLast_decomposition`. -/
theorem stopsAt15_tail_bound_actual
    {blocks : Blocks} (hs15 : StopsAt 15 blocks) :
    ∃ count : ℕ,
      word blocks = (word blocks).take 14 ++ returnTail count ∧
      count + (cut14Phase blocks).val < 4 ∧
      (word blocks).length = 15 + count := by
  have hlen : 15 ≤ (word blocks).length := hs15.length_lower
  have h14strict : 14 < (word blocks).length := by omega
  have hcut : cut14Phase blocks =
      phaseRun (prefixRight (word blocks) zeroDigits) 14 :=
    phaseRun_wordDigits_eq_prefixRight_zero h14strict
  have hlegal : Admissible (prefixRight (word blocks) zeroDigits) :=
    word_zero_tail_admissible blocks
  have hb : blocks ≠ [] := by
    intro hnil
    have hz := hs15.empty_iff.mp hnil
    omega
  have hprev : (word blocks.dropLast).length < 15 :=
    hs15.previous_lt hb
  have hprev_le : (word blocks.dropLast).length ≤ 14 := by omega
  by_cases hz : (cut14Phase blocks).val = 0
  · have hprev_eq : (word blocks.dropLast).length = 14 := by
      apply le_antisymm hprev_le
      by_contra hnot
      have hprev_lt : (word blocks.dropLast).length < 14 := by omega
      have hs14 := stopsAt14_of_dropLast_lt hs15 hprev_lt
      obtain ⟨_, _, hpositive, _⟩ :=
        unfinished_clock hs14 (by omega)
          (prefixRight (word blocks) zeroDigits) zeroDigits hlegal rfl
          (by omega)
      have hzero :
          phaseRun (prefixRight (word blocks) zeroDigits) 14 = 0 := by
        rw [← hcut]
        apply Fin.ext
        exact hz
      rw [hzero] at hpositive
      omega
    have hdecomp := word_dropLast_decomposition blocks hb
    have htake : (word blocks).take 14 = word blocks.dropLast := by
      calc
        (word blocks).take 14 =
            (word blocks.dropLast ++
              returnWord (blocks.getLast hb).val).take 14 := by
          rw [hdecomp]
        _ = word blocks.dropLast ++
              (returnWord (blocks.getLast hb).val).take
                (14 - (word blocks.dropLast).length) := by
          rw [List.take_append,
            List.take_of_length_le hprev_le]
        _ = word blocks.dropLast := by
          rw [hprev_eq]
          simp
    have hword :
        word blocks = (word blocks).take 14 ++
          returnTail (blocks.getLast hb).val := by
      calc
        word blocks = word blocks.dropLast ++
            returnWord (blocks.getLast hb).val := hdecomp
        _ = (word blocks).take 14 ++
            returnTail (blocks.getLast hb).val := by
          rw [← htake, returnWord_eq_returnTail]
    have hlen' : (word blocks).length =
        15 + (blocks.getLast hb).val := by
      rw [hdecomp, List.length_append, returnWord_length]
      omega
    have hcount : (blocks.getLast hb).val < 4 :=
      (blocks.getLast hb).isLt
    refine ⟨(blocks.getLast hb).val, hword, ?_, hlen'⟩
    rw [hz]
    simpa using hcount
  · have hpos : 0 < (cut14Phase blocks).val := by omega
    have hs14 := stopsAt15_positive_phase_implies_stopsAt14 hs15 hpos
    let count : ℕ := (word blocks).length - 15
    have hrem : (word blocks).length - 14 = count + 1 := by
      dsimp [count]
      omega
    obtain ⟨hclockword, hallowed, _, _, _⟩ :=
      stopsAt_complete_clock hs14 (by omega)
        (prefixRight (word blocks) zeroDigits) zeroDigits hlegal rfl
    rw [hrem] at hclockword hallowed
    have hword :
        word blocks = (word blocks).take 14 ++ returnTail count := by
      simpa only [completion_succ_eq_returnTail] using hclockword
    have hbound : count + (cut14Phase blocks).val < 4 := by
      have hphasepos :
          0 < (phaseRun (prefixRight (word blocks) zeroDigits) 14).val := by
        rw [← hcut]
        exact hpos
      rcases hallowed with ⟨hzero, _⟩ | ⟨_, _, hguard⟩
      · rw [hzero] at hphasepos
        omega
      · rw [hcut]
        omega
    have hlen' : (word blocks).length = 15 + count := by
      dsimp [count]
      omega
    exact ⟨count, hword, hbound, hlen'⟩

/-- Reverse clock extraction at a genuine threshold-15 word.  The premise
    `hprefix` identifies the actual right prefix, while `hphase` identifies
    the actual cut-14 phase.  The conclusion is the source's strict
    `count + rightRun < 4` constraint.  The `h14` premise is the legitimate
    positive-phase branch: it says that the last complete endpoint is before
    14, so `Allowed` at 14 is applicable. -/
theorem stopsAt15_positive_phase_tail_bound
    {blocks : Blocks} (hs15 : StopsAt 15 blocks)
    {rightPrefix : PairWord} {count : ℕ}
    {rightRun : Fin 4} {tail : Digits}
    (hprefix_len : rightPrefix.length = 14)
    (hprefix : word blocks = rightPrefix ++ returnTail count)
    (hphase : rightRun = phaseRun (prefixRight (word blocks) tail) 14)
    (h14 : StopsAt 14 blocks)
    (hpos : 0 < rightRun.val)
    (htail : Admissible (prefixRight (word blocks) tail)) :
    count + rightRun.val < 4 := by
  obtain ⟨_, hallowed, hbound, hlen, _⟩ :=
    stopsAt_complete_clock h14 (by omega)
      (prefixRight (word blocks) tail) tail htail rfl
  have hremain : (word blocks).length - 14 = count + 1 := by
    rw [hprefix, List.length_append, hprefix_len, returnTail_length]
    omega
  rw [hremain] at hallowed
  rcases hallowed with ⟨hrzero, _⟩ | ⟨hrpos, hcountpos, hguard⟩
  · have hrzero' : rightRun = 0 := hphase.trans hrzero
    rw [hrzero'] at hpos
    omega
  · rw [← hphase] at hrpos hguard
    omega

/-- When the complete word has a fresh block boundary at 14, the actual
    stopping bound itself gives `count < 4`; no `Allowed@14` premise is used. -/
theorem stopsAt15_phase_zero_tail_bound
    {blocks : Blocks} (hs15 : StopsAt 15 blocks)
    {rightPrefix : PairWord} {count : ℕ}
    {rightRun : Fin 4} {tail : Digits}
    (hprefix_len : rightPrefix.length = 14)
    (hprefix : word blocks = rightPrefix ++ returnTail count)
    (hphase : rightRun = phaseRun (prefixRight (word blocks) tail) 14)
    (hz : rightRun.val = 0) :
    count + rightRun.val < 4 := by
  have hupper := hs15.length_upper
  rw [hprefix, List.length_append, hprefix_len, returnTail_length] at hupper
  have hcount : count < 4 := by omega
  rw [hz]
  simpa using hcount

/-- The reverse direction is stated with the two genuine stopping branches.
    In the positive-phase branch the caller supplies the actual `StopsAt 14`
    witness; in the zero-phase branch the previous endpoint is exactly the
    fresh boundary and the length bound supplies the tail bound. -/
theorem stopsAt15_tail_bound
    {blocks : Blocks} (hs15 : StopsAt 15 blocks)
    {rightPrefix : PairWord} {count : ℕ}
    {rightRun : Fin 4} {tail : Digits}
    (hprefix_len : rightPrefix.length = 14)
    (hprefix : word blocks = rightPrefix ++ returnTail count)
    (hphase : rightRun = phaseRun (prefixRight (word blocks) tail) 14)
    (hpositive_has14 : 0 < rightRun.val → StopsAt 14 blocks)
    (htail : Admissible (prefixRight (word blocks) tail)) :
    count + rightRun.val < 4 := by
  by_cases hz : rightRun.val = 0
  · exact stopsAt15_phase_zero_tail_bound hs15 hprefix_len hprefix hphase hz
  · have hpos : 0 < rightRun.val := by omega
    exact stopsAt15_positive_phase_tail_bound hs15 hprefix_len hprefix hphase
      (hpositive_has14 hpos) hpos htail

/-- Boundary whole-safe is deliberately absent from the completion theorem.
    This alias records the actual shape used by endpoint consumers and makes
    the separation explicit: `trace_cut14_completion` proves only
    `StopsAt15` and the word/length equations. -/
theorem trace_cut14_completion_no_wholeSafe
    {j : Fin 128} {w : PairWord}
    (ht : Trace zeroStateId w j) (hw : w.length = 14)
    (rightRun : Fin 4) (hphase : rightPhaseAt j = rightRun)
    (count : ℕ) (hcount : count + rightRun.val < 4) :
    ∃ blocks : Blocks,
      StopsAt 15 blocks ∧
      word blocks = rightWord w ++ returnTail count ∧
      (word blocks).length = 15 + count :=
  trace_cut14_completion ht hw rightRun hphase count hcount

end RauzyN4.R148ActualSecondMacroStoppingCompletion

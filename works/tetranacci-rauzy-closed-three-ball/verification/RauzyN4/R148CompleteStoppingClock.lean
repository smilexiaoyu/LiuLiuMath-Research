import RauzyN4.R148RelativeBeliefPortals
import RauzyN4.OriginalStoppingCellStars

/-! Exact stopping clocks at an arbitrary actual binary cut.

The finite context retains the number of trailing ones at the cut.  This
file identifies every complete stopping source with exactly the remaining
word 1^(i-1)0, or the empty word when the cut is already at a block end.
All words and phases below belong to actual infinite admissible addresses.
No representative history, uniform stopping length, or interior portal is
assumed. -/
noncomputable section
open Set
namespace RauzyN4.R148CompleteStoppingClock
open OriginalStopping BinaryRuns OriginalContextCandidateGeometry
open R148AllHistoryContextSemantics R148EqualityTailData
set_option autoImplicit false
set_option maxHeartbeats 6000000

/-- The frozen completion index is its actual binary length. -/
def completion (i : ℕ) : PairWord :=
  if i = 0 then [] else returnWord (i-1)

/-- Exactly the stopping choices at an actual phase.  At phase zero the
word is already complete; otherwise at least one bit remains. -/
def Allowed (r : Fin 4) (i : ℕ) : Prop :=
  (r = 0 ∧ i = 0) ∨ (0 < r.val ∧ 0 < i ∧ r.val+i ≤ 4)

@[simp] theorem completion_zero : completion 0 = [] := by simp [completion]

theorem completion_of_pos {i : ℕ} (hi : 0 < i) :
    completion i = returnWord (i-1) := by
  simp [completion, Nat.ne_of_gt hi]

theorem completion_length (i : ℕ) : (completion i).length = i := by
  by_cases hi : i = 0
  · simp [completion, hi]
  · rw [completion, if_neg hi, returnWord_length]
    omega

theorem allowed_iff (r : Fin 4) (i : ℕ) :
    Allowed r i ↔
      (r = 0 ∧ i = 0) ∨ (r ≠ 0 ∧ 1 ≤ i ∧ i ≤ 4-r.val) := by
  fin_cases r <;> simp [Allowed] <;> omega

theorem phaseRun_zero_of_previous_false
    (e : Digits) (n : ℕ) (hn : 0 < n) (hz : e (n-1) = false) :
    phaseRun e n = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have hz' : e n = false := by simpa using hz
    simp [phaseRun, phaseWindow, hz']

/-- Every complete word resets the actual run, for every subsequent tail. -/
theorem phaseRun_complete_word (blocks : Blocks) (tail : Digits) :
    phaseRun (prefixRight (word blocks) tail) (word blocks).length = 0 := by
  by_cases hb : blocks = []
  · subst blocks
    rfl
  · apply phaseRun_zero_of_previous_false
    · have hbpos : 0 < blocks.length := List.length_pos_iff.mpr hb
      have hl := blocks_length_le_word_length blocks
      omega
    · exact word_terminal_zero blocks hb tail

/-- An actual legal segment of r ones starting at phase zero has phase r.
This is a statement about the original `phaseRun`, including its seam. -/
theorem phaseRun_true_segment
    (e : Digits) (he : Admissible e) (k r : ℕ)
    (hreset : phaseRun e k = 0)
    (hones : ∀ j < r, e (k+j) = true) :
    (phaseRun e (k+r)).val = r := by
  revert hones
  induction r with
  | zero =>
    intro _
    simp [hreset]
  | succ r ih =>
    intro hones
    have hprev := ih (fun j hj => hones j (by omega))
    have hstep := phaseRun_step_of_no1111 e (k+r) he
    have hbit : e (k+r) = true := hones r (by omega)
    simpa [Step, hbit, hprev, Nat.add_assoc] using hstep

theorem drop_returnWord (m r : ℕ) (hr : r ≤ m) :
    (returnWord m).drop r = returnWord (m-r) := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst r
    rfl
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      simpa [returnWord, Nat.succ_sub_succ] using ih r (by omega)

/-- Inside the last block, the phase is exactly the number of ones already
read since the previous complete endpoint.  The unconsumed list is exact. -/
theorem unfinished_clock
    {n : ℕ} {blocks : Blocks} (hs : StopsAt n blocks) (hn : 0 < n)
    (e tail : Digits) (he : Admissible e)
    (heq : e = prefixRight (word blocks) tail)
    (hstrict : n < (word blocks).length) :
    (phaseRun e n).val = n-(word blocks.dropLast).length ∧
      (word blocks).drop n = returnWord ((word blocks).length-n-1) ∧
      0 < (phaseRun e n).val ∧
      (phaseRun e n).val + ((word blocks).length-n) ≤ 4 := by
  have hb : blocks ≠ [] := by
    intro h
    have hzero := hs.empty_iff.mp h
    omega
  let k := (word blocks.dropLast).length
  let v := (blocks.getLast hb).val
  have hk : k < n := hs.previous_lt hb
  have hv : v < 4 := (blocks.getLast hb).isLt
  have hdecomp := word_dropLast_decomposition blocks hb
  have hlen : (word blocks).length = k+(v+1) := by
    rw [hdecomp, List.length_append, returnWord_length]
  have hcut : n-k ≤ v := by omega
  have heq' : e = prefixRight (word blocks.dropLast)
      (Coloured.returnDigits v tail) := by
    rw [heq, hdecomp, prefixRight_append, prefixRight_returnWord]
  have hreset : phaseRun e k = 0 := by
    rw [heq']
    exact phaseRun_complete_word blocks.dropLast _
  have hones : ∀ j < n-k, e (k+j) = true := by
    intro j hj
    rw [heq', prefixRight_at_length]
    exact returnDigits_initial_ones v tail j (by omega)
  have hphase : (phaseRun e n).val = n-k := by
    have h := phaseRun_true_segment e he k (n-k) hreset hones
    have hindex : k+(n-k) = n := by omega
    rwa [hindex] at h
  have hdrop : (word blocks).drop n = returnWord ((word blocks).length-n-1) := by
    calc
      (word blocks).drop n =
          (word blocks.dropLast ++ returnWord v).drop n :=
        congrArg (fun w : PairWord => w.drop n) hdecomp
      _ = (returnWord v).drop (n-k) := by
        rw [List.drop_append,
          List.drop_of_length_le (show (word blocks.dropLast).length ≤ n from hk.le),
          List.nil_append]
      _ = returnWord (v-(n-k)) := drop_returnWord v (n-k) hcut
      _ = returnWord ((word blocks).length-n-1) := by
        congr 1
        omega
  exact ⟨hphase, hdrop, by omega, by omega⟩

/-- Every complete source at the stopping layer has exactly one displayed
completion index, namely its remaining length.  The bound is the original
n..n+3 stopping bound, and no equal-length replacement is made. -/
theorem stopsAt_complete_clock
    {n : ℕ} {blocks : Blocks} (hs : StopsAt n blocks) (hn : 0 < n)
    (e tail : Digits) (he : Admissible e)
    (heq : e = prefixRight (word blocks) tail) :
    word blocks = (word blocks).take n ++ completion ((word blocks).length-n) ∧
      Allowed (phaseRun e n) ((word blocks).length-n) ∧
      (word blocks).length-n ≤ 3 ∧
      (word blocks).length = n+((word blocks).length-n) ∧
      (n < (word blocks).length →
        (phaseRun e n).val = n-(word blocks.dropLast).length) := by
  have hlower := hs.length_lower
  have hupper := hs.length_upper
  have hbound : (word blocks).length-n ≤ 3 := by omega
  have hlength : (word blocks).length = n+((word blocks).length-n) := by omega
  by_cases hdone : n = (word blocks).length
  · have hremaining : (word blocks).length-n = 0 := by omega
    have hphase : phaseRun e n = 0 := by
      rw [hdone, heq]
      exact phaseRun_complete_word blocks tail
    refine ⟨?_, Or.inl ⟨hphase, hremaining⟩, hbound, hlength, ?_⟩
    · simp [hdone, completion]
    · intro h
      omega
  · have hstrict : n < (word blocks).length := by omega
    obtain ⟨hphase, hdrop, hpos, hguard⟩ :=
      unfinished_clock hs hn e tail he heq hstrict
    have hremaining : 0 < (word blocks).length-n := by omega
    refine ⟨?_, Or.inr ⟨hpos, hremaining, hguard⟩, hbound, hlength,
      fun _ => hphase⟩
    rw [completion_of_pos hremaining, ← hdrop]
    exact (List.take_append_drop n (word blocks)).symm

theorem take_returnWord (m r : ℕ) (hr : r ≤ m) :
    (returnWord m).take r = List.replicate r (true,true) := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst r
    rfl
  | succ m ih =>
    cases r with
    | zero => rfl
    | succ r =>
      simpa [returnWord, List.replicate_succ] using
        congrArg (List.cons (true,true)) (ih r (by omega))

theorem returnWord_add (r s : ℕ) :
    returnWord (r+s) = List.replicate r (true,true) ++ returnWord s := by
  induction r with
  | zero => simp
  | succ r ih =>
    simpa [Nat.succ_add, returnWord, List.replicate_succ, ih]

/-- Conversely, every allowed completion at the same cut is an actual
complete first-return word.  Only the last block is changed.  The output
therefore retains the genuine first endpoint at or after n. -/
theorem allowed_completion_realized
    {n : ℕ} {blocks : Blocks} (hs : StopsAt n blocks) (hn : 0 < n)
    (e tail : Digits) (he : Admissible e)
    (heq : e = prefixRight (word blocks) tail)
    (i : ℕ) (hi : Allowed (phaseRun e n) i) :
    ∃ blocks' : Blocks, StopsAt n blocks' ∧
      word blocks' = (word blocks).take n ++ completion i ∧
      (word blocks').length = n+i := by
  obtain ⟨hword, hallowed, hbound, hlength, hphase⟩ :=
    stopsAt_complete_clock hs hn e tail he heq
  rcases hi with ⟨hr0, hi0⟩ | ⟨hrpos, hipos, hguard⟩
  · have hremaining : (word blocks).length-n = 0 := by
      rcases hallowed with ⟨_, hrem⟩ | ⟨hrpos, _, _⟩
      · exact hrem
      · rw [hr0] at hrpos
        simp at hrpos
    refine ⟨blocks, hs, ?_, ?_⟩
    · simpa only [hi0, hremaining] using hword
    · omega
  · have hb : blocks ≠ [] := by
      intro h
      have hzero := hs.empty_iff.mp h
      omega
    have hstrict : n < (word blocks).length := by
      have hlower := hs.length_lower
      rcases hallowed with ⟨hr0, _⟩ | ⟨_, hrempos, _⟩
      · rw [hr0] at hrpos
        simp at hrpos
      · omega
    let k := (word blocks.dropLast).length
    let r := (phaseRun e n).val
    let v := (blocks.getLast hb).val
    have hk : k < n := hs.previous_lt hb
    have hr : r = n-k := hphase hstrict
    have hrpos' : 0 < r := hrpos
    have hguard' : r+i ≤ 4 := hguard
    have hdecomp := word_dropLast_decomposition blocks hb
    have hlen : (word blocks).length = k+(v+1) := by
      rw [hdecomp, List.length_append, returnWord_length]
    have hcut : n-k ≤ v := by omega
    let colour : Coloured.Colour := ⟨r+i-1, by omega⟩
    let blocks' : Blocks := blocks.dropLast ++ [colour]
    have hnewword : word blocks' = word blocks.dropLast ++ returnWord (r+i-1) := by
      simp [blocks', word_append, word, colour]
    have hnewlen : (word blocks').length = n+i := by
      rw [hnewword, List.length_append, returnWord_length]
      change k+(r+i-1+1) = n+i
      omega
    have hnewne : blocks' ≠ [] := by simp [blocks']
    have hnewdrop : blocks'.dropLast = blocks.dropLast := by simp [blocks']
    have hnewstop : StopsAt n blocks' := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hnewlen]
        omega
      · simp [hnewne, Nat.ne_of_gt hn]
      · intro _
        rw [hnewdrop]
        exact hk
    have htake : (word blocks).take n =
        word blocks.dropLast ++ List.replicate r (true,true) := by
      calc
        (word blocks).take n =
            (word blocks.dropLast ++ returnWord v).take n :=
          congrArg (fun w : PairWord => w.take n) hdecomp
        _ = word blocks.dropLast ++ (returnWord v).take (n-k) := by
          rw [List.take_append,
            List.take_of_length_le (show (word blocks.dropLast).length ≤ n from hk.le)]
        _ = word blocks.dropLast ++ List.replicate r (true,true) := by
          rw [take_returnWord v (n-k) hcut, ← hr]
    refine ⟨blocks', hnewstop, ?_, hnewlen⟩
    calc
      word blocks' = word blocks.dropLast ++ returnWord (r+i-1) := hnewword
      _ = word blocks.dropLast ++
          (List.replicate r (true,true) ++ returnWord (i-1)) := by
        rw [show r+i-1 = r+(i-1) by omega, returnWord_add]
      _ = (word blocks).take n ++ completion i := by
        rw [htake, completion_of_pos hipos, List.append_assoc]

/-- A segment can be read using the actual shifted address functions. -/
theorem pairPrefixAt_drop (d e : Digits) (m n : ℕ) :
    pairPrefixAt d e m n = pairPrefixAt (drop m d) (drop m e) 0 n := by
  unfold pairPrefixAt
  apply congrArg List.ofFn
  funext i
  simp [drop]

/-- At the same binary cut, the right diagonalized tape of an actual
complete source is literally the taken prefix of that source word. -/
theorem rightWord_actual_prefix_eq_take
    (w : PairWord) (hw : DiagonalWord w) (d tail : Digits)
    (n : ℕ) (hn : n ≤ w.length) :
    rightWord (pairPrefixAt d (prefixRight w tail) 0 n) = w.take n := by
  induction n generalizing w d with
  | zero => simp [pairPrefixAt, rightWord]
  | succ n ih =>
    cases w with
    | nil => simp at hn
    | cons a w =>
      have ha : a.1 = a.2 := hw a (by simp)
      have hwt : DiagonalWord w := fun b hb => hw b (by simp [hb])
      have hnt : n ≤ w.length := by simpa using hn
      rw [pairPrefixAt_succ]
      change (a.2,a.2) ::
          rightWord (pairPrefixAt d (cons a.2 (prefixRight w tail)) 1 n) =
        a :: w.take n
      have haa : (a.2,a.2) = a := by
        apply Prod.ext
        · exact ha.symm
        · rfl
      rw [haa, pairPrefixAt_drop, drop_one_cons,
        ih (w := w) (hw := hwt) (d := drop 1 d) (hn := hnt)]

theorem rightWord_diagonal (w : PairWord) : DiagonalWord (rightWord w) := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  rfl

theorem rightWord_actual_prefix_self (w : PairWord) (d tail : Digits) :
    rightWord (pairPrefixAt d (prefixRight w tail) 0 w.length) = rightWord w := by
  have h := rightWord_actual_prefix_eq_take (rightWord w) (rightWord_diagonal w)
    d tail w.length (by simp)
  have ht : (rightWord w).take w.length = rightWord w :=
    List.take_of_length_le (by simp)
  rw [ht] at h
  simpa only [prefixRight_rightWord] using h

/-- The finite trace fixes the actual right run at its endpoint.  This
version accepts an arbitrary matching finite phase path, not a selected
periodic tail or an assumed endpoint phase. -/
theorem trace_right_phase_endpoint
    {i j : Fin 128} {w : PairWord}
    (ht : R148EqualityTailRealization.Trace i w j)
    (r : ℕ → Fin 4) (hzero : r 0 = rightPhaseAt i)
    (hstep : ∀ k < w.length, Step (r k) (r (k+1)) (wordDigits w k)) :
    r w.length = rightPhaseAt j := by
  induction w generalizing i r with
  | nil =>
    have hij := (trace_nil_iff i j).mp ht
    simpa only [List.length_nil, hij] using hzero
  | cons a w ih =>
    obtain ⟨k, hedge, hrest⟩ := trace_cons_iff.mp ht
    have hfirst : Step (r 0) (r 1) a.2 := hstep 0 (by simp)
    rw [hzero] at hfirst
    have hnext : r 1 = rightPhaseAt k := by
      apply Fin.ext
      have htarget := hedge.2.2
      dsimp only [Step] at hfirst htarget
      exact hfirst.trans htarget.symm
    have htail : ∀ m < w.length,
        Step (r (m+1)) (r ((m+1)+1)) (wordDigits w m) := by
      intro m hm
      have h := hstep (m+1) (by simpa using hm)
      simpa only [wordDigits, cons_succ] using h
    have h := ih (i := k) (r := fun m => r (m+1))
      (ht := hrest) (hzero := hnext) (hstep := htail)
    simpa only [List.length_cons] using h

theorem trace_right_phase_actual
    {j : Fin 128} {w : PairWord}
    (ht : R148EqualityTailRealization.Trace zeroStateId w j) :
    phaseRun (prefixRight w (tailDigitR j)) w.length = rightPhaseAt j := by
  have hlegal := (R148EqualityTailRealization.zero_initial_trace_realizes_same_point ht).2.1
  have hroot : rightPhaseAt zeroStateId = 0 := by decide +kernel
  apply trace_right_phase_endpoint ht (phaseRun (prefixRight w (tailDigitR j)))
  · simp [phaseRun, hroot]
  · intro k hk
    have h := phaseRun_step_of_no1111 (prefixRight w (tailDigitR j)) k hlegal
    simpa only [wordDigits_at_lt w (tailDigitR j) hk] using h

/-- Every table vertex with a genuine actual history, and every allowed
completion index of that vertex, has a complete source cell at that SAME
cut.  Thus none of the finite candidate vertices is only a formal label. -/
theorem trace_completion_realized
    {j : Fin 128} {w : PairWord}
    (ht : R148EqualityTailRealization.Trace zeroStateId w j)
    (hn : 0 < w.length) (i : ℕ) (hi : Allowed (rightPhaseAt j) i) :
    ∃ blocks : Blocks, StopsAt w.length blocks ∧
      word blocks = rightWord w ++ completion i ∧
      (word blocks).length = w.length+i := by
  let e : Digits := prefixRight w (tailDigitR j)
  have he : Admissible e :=
    (R148EqualityTailRealization.zero_initial_trace_realizes_same_point ht).2.1
  obtain ⟨blocks, tail, htail, heq, hs⟩ := exists_stopping_factor w.length e he
  have hrun : phaseRun e w.length = rightPhaseAt j := trace_right_phase_actual ht
  have hi' : Allowed (phaseRun e w.length) i := by rwa [hrun]
  obtain ⟨blocks', hstop, hword, hlength⟩ :=
    allowed_completion_realized hs hn e tail he heq i hi'
  have htake : (word blocks).take w.length = rightWord w := by
    let d : Digits := fun _ => false
    have h₁ : rightWord (pairPrefixAt d e 0 w.length) =
        (word blocks).take w.length := by
      rw [heq]
      exact rightWord_actual_prefix_eq_take (word blocks) (word_diagonal blocks)
        d tail w.length hs.length_lower
    have h₂ : rightWord (pairPrefixAt d e 0 w.length) = rightWord w :=
      rightWord_actual_prefix_self w d (tailDigitR j)
    exact h₁.symm.trans h₂
  exact ⟨blocks', hstop, hword.trans (congrArg (fun p => p ++ completion i) htake), hlength⟩

/-- Every literal hit-star source is bound to the actual left-address
context, with its exact right belief, carry/run state, and completion clock.
All aliases are retained by the universal quantifier over `blocks`. -/
theorem hitStar_source_context_completion
    (n : ℕ) (hn : 0 < n) (x : stablePlane)
    (d : Digits) (hd : Admissible d) (hxd : originalCode d = (x : R4))
    (blocks : Blocks) (hblocks : blocks ∈ hitStar n x) :
    ∃ (e : Digits) (j : Fin 128) (i : Fin 4),
      Admissible e ∧ originalCode e = (x : R4) ∧
      (j, R148BoundaryObserver.leftRun (List.ofFn (fun k : Fin n => e k.val))) ∈
        actualContext (List.ofFn (fun k : Fin n => d k.val)) ∧
      nativeState j = actualState d e n ∧
      Allowed (rightPhaseAt j) i.val ∧
      word blocks = rightWord (pairPrefixAt d e 0 n) ++ completion i.val ∧
      StopsAt n blocks ∧ (word blocks).length = n+i.val := by
  obtain ⟨hstop, hx⟩ := (mem_hitStar n x blocks).mp hblocks
  have hs : StopsAt n blocks := (mem_stoppingWords n blocks).mp hstop
  obtain ⟨tail, hlegal, hcode⟩ := hx
  let e : Digits := prefixRight (word blocks) tail
  have he : Admissible e := hlegal
  have hxe : originalCode e = (x : R4) := hcode
  have hde : originalCode d = originalCode e := hxd.trans hxe.symm
  obtain ⟨j, hj, hstate⟩ := actual_equal_prefix_context hd he hde n
  obtain ⟨hword, hallowed, hbound, hlength, hphase⟩ :=
    stopsAt_complete_clock hs hn e tail he rfl
  let i : Fin 4 := ⟨(word blocks).length-n, by omega⟩
  have hright : rightWord (pairPrefixAt d e 0 n) = (word blocks).take n :=
    rightWord_actual_prefix_eq_take (word blocks) (word_diagonal blocks)
      d tail n hs.length_lower
  have hrun : rightPhaseAt j = phaseRun e n :=
    congrArg NativeState.rightPhase hstate
  refine ⟨e, j, i, he, hxe, hj, hstate, ?_, ?_, hs, hlength⟩
  · change Allowed (rightPhaseAt j) ((word blocks).length-n)
    rwa [hrun]
  · change word blocks = rightWord (pairPrefixAt d e 0 n) ++
      completion ((word blocks).length-n)
    rw [hright]
    exact hword

end RauzyN4.R148CompleteStoppingClock

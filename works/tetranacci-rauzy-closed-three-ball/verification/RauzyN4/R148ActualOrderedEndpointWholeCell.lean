import RauzyN4.R148OrderedContextStep
import RauzyN4.R148ActualWholeCellSafety
import RauzyN4.R148ActualStoppingSourceSeed
import RauzyN4.R148ActualStoppingPairAdmissionBridge

/-!
UNCOMPILED WORKSPACE RESEARCH CANDIDATE. No Lean/lake/native/audit/lease run.

For every actual complete left prefix and every literal GI endpoint in its
all-history row, every legal NONEMPTY first-return completion constructs a
unique actual complete Blocks cell at threshold |left|+1. The whole carrier,
source-seed predicate, safety and complete original word order are outputs.
The normalization uses the true integer carry and retains all infinite tails.

This does not assume a caller-supplied right Blocks, common prefix, contact
frame, topology, component label or JSON truth. It does not prove the reverse
contact census, the finite 900/1116 classification, all-q owner scheduling,
all-q attachment PC, ordinary pi1 surjectivity or local image zero.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualOrderedEndpointWholeCell

open OriginalStopping BinaryRuns OriginalContextCandidateGeometry
open AffineCylinderInteriors R148CarryCoordinates
open R148EqualityTailData R148EqualityTailRealization
open R148AllHistoryContextSemantics R148CompleteStoppingClock
open R148ActualStoppingLayerHit R148ActualStoppingSourceSeed
open R148ActualWholeCellSafety R148ActualMacroPredecessorNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

abbrev GI := R148GIOrderedHistoryData.OrderedTriple

def actualOrderedRow (p : OriginalStopping.Blocks) :
    Finset R148GIOrderedHistoryData.OrderedTriple :=
  R148OrderedContextStep.orderedContextFinset
    (((word p).map Prod.fst).foldl
      R148GIOrderedHistoryData.orderedContextNext
      R148GIOrderedHistoryData.orderedInitialContextId)

def endpointCutOffset (t : GI) (n : ℕ) : Z4 :=
  -toNative (carryAt t.equalityId) + wordShift (returnWord n)

/-- The entire complete right cell in the common LEFT CUT frame. -/
def endpointCutCarrier (t : GI) (n : ℕ) : Set stablePlane :=
  normalFormHomeomorph (n + 1) (endpointCutOffset t n) '' planeTranslate 0

def endpointBefore (t : GI) (leftCount rightCount : ℕ) : Prop :=
  rightCount < leftCount ∨
    (rightCount = leftCount ∧
      t.orderTag = R148OrderedHistorySemantics.orderGreater)

def actualOrdinaryPredecessor (p : OriginalStopping.Blocks)
    (c : Coloured.Colour) (b : OriginalStopping.Blocks) : Prop :=
  StopsAt ((word p).length + 1) b ∧
    planeCell b ⊆ interior (planeTranslate 0) ∧
    (sourceSeed (interior (planeTranslate 0)) (word p).length b ∨
      R148ActualOriginalPredecessorOrder.actualPairWordLT
        (word b) (word (p ++ [c])))

def endpointOrdinaryPredecessor (t : GI) (leftCount rightCount : ℕ) : Prop :=
  R148EPActualPredicateBridge.wholeSafe t.boundaryId
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail rightCount) ∧
    (R148EPActualPredicateBridge.oldSeed t.boundaryId
        (rightPhaseAt t.equalityId)
        (R148ActualSecondMacroStoppingCompletion.rightReturnTail rightCount) ∨
      endpointBefore t leftCount rightCount)

/-- This Prop contains actual words and actual whole-set statements. -/
structure ActualEndpointCompleteCell (p : OriginalStopping.Blocks) (t : GI)
    (n : ℕ) (b : OriginalStopping.Blocks) : Prop where
  witness : ∃ w : PairWord,
    w.map Prod.fst = (word p).map Prod.fst ∧
      Trace zeroStateId w t.equalityId ∧
      R148BoundaryObserver.leftRun (w.map Prod.snd) =
        R148BoundarySubsetData.boundarySubset t.boundaryId ∧
      R148OrderedHistorySemantics.orderTagRead
        R148OrderedHistorySemantics.orderEqual w = t.orderTag ∧
      word b = rightWord w ++ returnWord n
  complete : StopsAt ((word p).length + 1) b
  length : (word b).length = (word p).length + n + 1
  offset : normalizedOffset (word p) (word b) = endpointCutOffset t n
  whole : planeCell b = wordHomeomorph (word p) '' endpointCutCarrier t n
  safe : planeCell b ⊆ interior (planeTranslate 0) ↔
    R148EPActualPredicateBridge.wholeSafe t.boundaryId
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail n)
  seed : sourceSeed (interior (planeTranslate 0)) (word p).length b ↔
    R148EPActualPredicateBridge.oldSeed t.boundaryId (rightPhaseAt t.equalityId)
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail n)
  order : ∀ c : Coloured.Colour,
    R148ActualOriginalPredecessorOrder.actualPairWordLT
      (word b) (word (p ++ [c])) ↔ endpointBefore t c.val n
  predecessor : ∀ c : Coloured.Colour,
    actualOrdinaryPredecessor p c b ↔ endpointOrdinaryPredecessor t c.val n

private theorem diagonal_rebuild (u : PairWord) :
    DiagonalWord u → (u.map Prod.fst).map (fun a => (a, a)) = u := by
  induction u with
  | nil => intro _; rfl
  | cons a u ih =>
    intro hd
    have ha : a.1 = a.2 := hd a (by simp)
    have hu : DiagonalWord u := fun b hb => hd b (by simp [hb])
    have hhead : (a.1, a.1) = a := Prod.ext rfl ha
    simpa only [List.map_cons] using congrArg₂ List.cons hhead (ih hu)

private theorem leftWord_eq_actual_word (p : OriginalStopping.Blocks)
    (w : PairWord) (hleft : w.map Prod.fst = (word p).map Prod.fst) :
    leftWord w = word p := by
  calc
    leftWord w = (w.map Prod.fst).map (fun a => (a, a)) := by
      simp only [leftWord, List.map_map, Function.comp_def]
    _ = ((word p).map Prod.fst).map (fun a => (a, a)) :=
      congrArg (fun u : List Bool => u.map (fun a => (a, a))) hleft
    _ = word p := diagonal_rebuild (word p) (word_diagonal p)

private theorem diagonal_tapes_equal (u : PairWord) :
    DiagonalWord u → u.map Prod.fst = u.map Prod.snd := by
  induction u with
  | nil => intro _; rfl
  | cons a u ih =>
    intro hd
    have ha : a.1 = a.2 := hd a (by simp)
    have hu : DiagonalWord u := fun b hb => hd b (by simp [hb])
    simpa only [List.map_cons] using congrArg₂ List.cons ha (ih hu)

private theorem returnWord_right_bits (n : ℕ) :
    (returnWord n).map Prod.snd =
      R148ActualSecondMacroStoppingCompletion.rightReturnTail n := by
  rw [R148ActualSecondMacroStoppingCompletion.returnWord_eq_returnTail]
  exact R148ActualSecondMacroStoppingCompletion.returnTail_rightBits n

private theorem append_return_succ
    {q : ℕ} {a : OriginalStopping.Blocks}
    (hlen : (word a).length = q) (n : ℕ) (hn : n < 4) :
    StopsAt (q + 1) (a ++ [⟨n, hn⟩]) ∧
      word (a ++ [⟨n, hn⟩]) = word a ++ returnWord n ∧
      (word (a ++ [⟨n, hn⟩])).length = q + n + 1 := by
  have hword : word (a ++ [⟨n, hn⟩]) = word a ++ returnWord n := by
    rw [word_append]
    simp only [word, List.append_nil]
  have hlen' : (word (a ++ [⟨n, hn⟩])).length = q + n + 1 := by
    rw [hword, List.length_append, hlen, returnWord_length]
    omega
  have hnonempty : a ++ [(⟨n, hn⟩ : Fin 4)] ≠ [] := by simp
  have hdrop : (a ++ [(⟨n, hn⟩ : Fin 4)]).dropLast = a := by
    rw [List.dropLast_append_of_ne_nil (by simp)]
    simp
  refine ⟨⟨?_, ?_, ?_⟩, hword, hlen'⟩
  · rw [hlen']
    omega
  · constructor
    · intro hempty
      exact (hnonempty hempty).elim
    · intro hzero
      omega
  · intro _
    rw [hdrop, hlen]
    omega

private theorem phase_zero_cut_completion
    {j : Fin 128} {w : PairWord} (ht : Trace zeroStateId w j)
    (hj : rightPhaseAt j = 0) :
    ∃ a : OriginalStopping.Blocks,
      StopsAt w.length a ∧ word a = rightWord w ∧
      (word a).length = w.length := by
  by_cases hzero : w.length = 0
  · have hw : w = [] := List.length_eq_zero_iff.mp hzero
    subst w
    refine ⟨[], ?_, rfl, rfl⟩
    refine ⟨le_rfl, ?_, ?_⟩
    · simp
    · intro h
      exact (h rfl).elim
  · obtain ⟨a, hs, hw, hlen⟩ :=
      trace_completion_realized ht (by omega) 0 (Or.inl ⟨hj, rfl⟩)
    exact ⟨a, hs, by simpa only [completion_zero, List.append_nil] using hw,
      by simpa using hlen⟩

/-- The old-cut clock and the next-layer clock are deliberately distinct.
Phase zero appends a new block; positive phase completes its current block. -/
private theorem trace_next_layer_completion
    {j : Fin 128} {w : PairWord} (ht : Trace zeroStateId w j)
    (n : ℕ) (hn : n + (rightPhaseAt j).val < 4) :
    ∃ b : OriginalStopping.Blocks,
      StopsAt (w.length + 1) b ∧
      word b = rightWord w ++ returnWord n ∧
      (word b).length = w.length + n + 1 ∧
      (rightPhaseAt j = 0 →
        word (cutAncestor w.length b) = rightWord w) ∧
      (rightPhaseAt j ≠ 0 → cutAncestor w.length b = b) := by
  by_cases hz : rightPhaseAt j = 0
  · obtain ⟨a, _, hworda, hlena⟩ := phase_zero_cut_completion ht hz
    have hn4 : n < 4 := by omega
    obtain ⟨hs, hword, hlen⟩ := append_return_succ hlena n hn4
    let b : OriginalStopping.Blocks := a ++ [⟨n, hn4⟩]
    have hdrop : b.dropLast = a := by
      dsimp [b]
      rw [List.dropLast_append_of_ne_nil (by simp)]
      simp
    refine ⟨b, hs, ?_, hlen, ?_, ?_⟩
    · exact hword.trans (congrArg (fun u => u ++ returnWord n) hworda)
    · intro _
      rw [cutAncestor, hdrop, if_pos hlena]
      exact hworda
    · intro hnot
      exact (hnot hz).elim
  · have hpos : 0 < (rightPhaseAt j).val := by
      have hneval : (rightPhaseAt j).val ≠ 0 := by
        intro h
        apply hz
        exact Fin.ext h
      omega
    have hwpos : 0 < w.length := by
      by_contra hnot
      have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w
      have hij : zeroStateId = j := (trace_nil_iff _ _).mp ht
      subst j
      have hroot : rightPhaseAt zeroStateId = 0 := by decide +kernel
      exact hz hroot
    have hi : Allowed (rightPhaseAt j) (n + 1) :=
      Or.inr ⟨hpos, by omega, by omega⟩
    obtain ⟨b, hs, hword, hlen⟩ := trace_completion_realized ht hwpos (n + 1) hi
    have hword' : word b = rightWord w ++ returnWord n := by
      rw [hword, completion_of_pos (by omega)]
      simp
    have hlen' : (word b).length = w.length + n + 1 := by omega
    have hs' : StopsAt (w.length + 1) b := by
      apply R148ActualSecondMacroStoppingCompletion.stopsAt_mono hs (by omega)
      omega
    have hbne : b ≠ [] := by
      intro hbzero
      have hzero := hs.empty_iff.mp hbzero
      omega
    have hprev : (word b.dropLast).length < w.length := hs.previous_lt hbne
    have hancestor : cutAncestor w.length b = b := by
      rw [cutAncestor, if_neg (by omega)]
    refine ⟨b, hs', hword', hlen', ?_, fun _ => hancestor⟩
    intro hjzero
    exact (hz hjzero).elim

private theorem integerM_sub_local (u v : Z4) :
    integerM (u - v) = integerM u - integerM v := by
  ext i
  fin_cases i <;> simp [integerM, mass] <;> ring

private theorem integerM_iterate_sub_local (q : ℕ) (u v : Z4) :
    (integerM^[q]) (u - v) = (integerM^[q]) u - (integerM^[q]) v := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [Function.iterate_succ_apply', ih, integerM_sub_local,
        Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem integerM_injective_local : Function.Injective integerM := by
  intro u v h
  simpa only [inverseIntegerM_integerM] using congrArg inverseIntegerM h

private theorem endpoint_offset_from_trace
    (p b : OriginalStopping.Blocks) (t : GI) (n : ℕ) (w : PairWord)
    (hleft : w.map Prod.fst = (word p).map Prod.fst)
    (ht : Trace zeroStateId w t.equalityId)
    (hword : word b = rightWord w ++ returnWord n) :
    normalizedOffset (word p) (word b) = endpointCutOffset t n := by
  have hlen : w.length = (word p).length := by
    simpa only [List.length_map] using congrArg List.length hleft
  have hleftWord := leftWord_eq_actual_word p w hleft
  have hroot : toNative (carryAt zeroStateId) = 0 := by decide +kernel
  have hcarry : wordCarry 0 w = toNative (carryAt t.equalityId) := by
    simpa only [hroot] using trace_native_carry ht
  have hbalance :
      (integerM^[(word p).length]) (toNative (carryAt t.equalityId)) =
        wordShift (word p) - wordShift (rightWord w) := by
    simpa only [hlen, hleftWord, hcarry, zero_add] using
      R148ActualStoppingPairAdmissionBridge.wordCarry_integer_balance 0 w
  apply integerM_injective_local.iterate (word p).length
  have hspec :
      (integerM^[(word p).length]) (normalizedOffset (word p) (word b)) =
        wordShift (word b) - wordShift (word p) := by
    apply eq_sub_iff_add_eq.mpr
    exact (add_comm _ _).trans (normalizedOffset_spec (word p) (word b)).symm
  have hwordShift : wordShift (word b) = wordShift (rightWord w) +
      (integerM^[(word p).length]) (wordShift (returnWord n)) := by
    rw [hword, R148ActualStoppingPairAdmissionBridge.wordShift_append,
      rightWord_length, hlen]
  calc
    (integerM^[(word p).length]) (normalizedOffset (word p) (word b)) =
        wordShift (word b) - wordShift (word p) := hspec
    _ = (integerM^[(word p).length]) (wordShift (returnWord n)) -
        (integerM^[(word p).length]) (toNative (carryAt t.equalityId)) := by
      rw [hwordShift, hbalance]
      abel
    _ = (integerM^[(word p).length]) (endpointCutOffset t n) := by
      have hsub : endpointCutOffset t n =
          wordShift (returnWord n) - toNative (carryAt t.equalityId) := by
        unfold endpointCutOffset
        abel
      rw [hsub, integerM_iterate_sub_local]

private theorem actual_safe_at_endpoint
    (b : OriginalStopping.Blocks) (t : GI) (n : ℕ) (w : PairWord)
    (hB : R148BoundaryObserver.leftRun (w.map Prod.snd) =
      R148BoundarySubsetData.boundarySubset t.boundaryId)
    (hword : word b = rightWord w ++ returnWord n) :
    planeCell b ⊆ interior (planeTranslate 0) ↔
      R148EPActualPredicateBridge.wholeSafe t.boundaryId
        (R148ActualSecondMacroStoppingCompletion.rightReturnTail n) := by
  rw [whole_planeCell_safe_iff_empty_boundary_history,
    R148EPActualPredicateBridge.wholeSafe_iff_empty_belief]
  have htape : (word b).map Prod.snd =
      w.map Prod.snd ++ R148ActualSecondMacroStoppingCompletion.rightReturnTail n := by
    rw [hword, List.map_append, returnWord_right_bits]
    simp only [rightWord, List.map_map, Function.comp_def]
  have hread : R148BoundaryObserver.leftRun ((word b).map Prod.snd) =
      boundaryRead (R148BoundarySubsetData.boundarySubset t.boundaryId)
        (R148ActualSecondMacroStoppingCompletion.rightReturnTail n) := by
    rw [htape]
    unfold R148BoundaryObserver.leftRun boundaryRead
    rw [List.foldl_append]
    change (R148ActualSecondMacroStoppingCompletion.rightReturnTail n).foldl
        R148BoundaryObserver.leftPost (R148BoundaryObserver.leftRun (w.map Prod.snd)) = _
    rw [hB]
  rw [hread]

private theorem same_stopping_whole_cell_labels
    (q : ℕ) (b c : OriginalStopping.Blocks)
    (hb : StopsAt q b) (hc : StopsAt q c)
    (hwhole : planeCell b = planeCell c) : b = c := by
  by_contra hne
  obtain ⟨x, hx⟩ := (planeCell_interior_isPathConnected b).nonempty
  have hxb : x ∈ planeCell b := interior_subset hx
  have hxc : x ∈ planeCell c := hwhole ▸ hxb
  exact Set.disjoint_left.mp
    (stopping_layer_non_invasion q b c
      ((mem_stoppingWords q b).mpr hb) ((mem_stoppingWords q c).mpr hc) hne)
    hx hxc

/-- No chosen right cell or geometry premise: every actual GI row endpoint
has exactly one whole complete right cell for every legal first-return tail.
The cell's safety, source seed, original order and common cut image are proved.
All complete prefixes, including the empty prefix, are quantified. -/
theorem ordered_endpoint_complete_cell_existsUnique
    (p : OriginalStopping.Blocks) (t : GI)
    (ht : t ∈ actualOrderedRow p) (n : ℕ)
    (hn : n + (rightPhaseAt t.equalityId).val < 4) :
    ∃! b : OriginalStopping.Blocks, ActualEndpointCompleteCell p t n b := by
  classical
  obtain ⟨w, hleft, htrace, hB, horder⟩ :=
    R148OrderedContextStep.ordered_actualPairWord_witness
      ((word p).map Prod.fst) t ht
  have hlenw : w.length = (word p).length := by
    simpa only [List.length_map] using congrArg List.length hleft
  obtain ⟨b, hstop, hword, hlen, hancestorZero, hancestorPos⟩ :=
    trace_next_layer_completion htrace n hn
  have hstop' : StopsAt ((word p).length + 1) b := by
    simpa only [hlenw] using hstop
  have hlen' : (word b).length = (word p).length + n + 1 := by omega
  have hoffset := endpoint_offset_from_trace p b t n w hleft htrace hword
  have hwhole : planeCell b = wordHomeomorph (word p) '' endpointCutCarrier t n := by
    rw [planeCell_eq_normalized_image p b (by omega)]
    unfold normalizedCell endpointCutCarrier
    rw [hoffset, show (word b).length - (word p).length = n + 1 by omega]
  have hsafe := actual_safe_at_endpoint b t n w hB hword
  have hseed : sourceSeed (interior (planeTranslate 0)) (word p).length b ↔
      R148EPActualPredicateBridge.oldSeed t.boundaryId (rightPhaseAt t.equalityId)
        (R148ActualSecondMacroStoppingCompletion.rightReturnTail n) := by
    by_cases hz : (rightPhaseAt t.equalityId).val = 0
    · have hphase : rightPhaseAt t.equalityId = 0 := Fin.ext hz
      have hancestor : word (cutAncestor (word p).length b) = rightWord w := by
        simpa only [hlenw] using hancestorZero hphase
      unfold sourceSeed R148EPActualPredicateBridge.oldSeed
      rw [if_pos hz, whole_planeCell_safe_iff_empty_boundary_history, hancestor]
      have htape : (rightWord w).map Prod.snd = w.map Prod.snd := by
        simp [rightWord, List.map_map, Function.comp_def]
      rw [htape, hB]
      exact R148EPActualPredicateBridge.boundarySubset_empty_iff_actual _
    · have hphase : rightPhaseAt t.equalityId ≠ 0 := by
        intro h
        exact hz (congrArg Fin.val h)
      have hancestor : cutAncestor (word p).length b = b := by
        simpa only [hlenw] using hancestorPos hphase
      unfold sourceSeed R148EPActualPredicateBridge.oldSeed
      rw [if_neg hz, hancestor]
      exact hsafe
  have hcompare : ∀ c : Coloured.Colour,
      R148ActualOriginalPredecessorOrder.actualPairWordLT
        (word b) (word (p ++ [c])) ↔ endpointBefore t c.val n := by
    intro c
    have hright : R148ActualOriginalPredecessorOrder.pairRightAddress (word b) =
        w.map Prod.snd ++ R148ActualSecondMacroStoppingCompletion.rightReturnTail n := by
      change (word b).map Prod.snd = _
      rw [hword, List.map_append, returnWord_right_bits]
      simp [rightWord, List.map_map, Function.comp_def]
    have hnewword : word (p ++ [c]) = word p ++ returnWord c.val := by
      rw [word_append]
      simp only [word, List.append_nil]
    have hleft' : R148ActualOriginalPredecessorOrder.pairRightAddress
        (word (p ++ [c])) =
          w.map Prod.fst ++ R148ActualSecondMacroStoppingCompletion.rightReturnTail c.val := by
      change (word (p ++ [c])).map Prod.snd = _
      rw [hnewword, List.map_append, returnWord_right_bits]
      have htapes : (word p).map Prod.snd = (word p).map Prod.fst := by
        exact (diagonal_tapes_equal (word p) (word_diagonal p)).symm
      rw [htapes, hleft]
    simpa only [endpointBefore, horder] using
      R148OrderedHistorySemantics.ordered_actual_pair_first_return_order_iff
        w (word b) (word (p ++ [c])) n c.val hright hleft'
  have hpred : ∀ c : Coloured.Colour,
      actualOrdinaryPredecessor p c b ↔ endpointOrdinaryPredecessor t c.val n := by
    intro c
    unfold actualOrdinaryPredecessor endpointOrdinaryPredecessor
    rw [hseed, hcompare c, hsafe]
    simp only [hstop', true_and]
  let cert : ActualEndpointCompleteCell p t n b :=
    ⟨⟨w, hleft, htrace, hB, horder, hword⟩, hstop', hlen', hoffset,
      hwhole, hsafe, hseed, hcompare, hpred⟩
  refine ⟨b, cert, ?_⟩
  intro c hc
  apply same_stopping_whole_cell_labels ((word p).length + 1) c b
    hc.complete cert.complete
  exact hc.whole.trans cert.whole.symm

end RauzyN4.R148ActualOrderedEndpointWholeCell

import RauzyN4.R148OrderedContextStep
import RauzyN4.R148ActualWholeCellSafety
import RauzyN4.R148ActualStoppingSourceSeed
import RauzyN4.R148ActualSecondMacroStoppingCompletion
import RauzyN4.R148CompleteStoppingClock
import RauzyN4.R148TraceInteriorPortals
import RauzyN4.R148ActualOriginalPredecessorOrder

/-!
  Actual all-q Bad1 whole-cell and primitive-new bridge.

  The sole external state premise is the literal GI fold of the actual
  complete `word p`.  The diagonal trace and boundary binding below are the
  necessary private proof fragments from R148ActualBad2HelperSafety, locally
  reused because that module deliberately keeps them private.  The actual
  word is retained throughout; no representative word is substituted.

  The row2355 diagonal boundary is 95.  Both actual return extensions 10 and
  110 take its boundary history to the empty boundary 29.  The whole-cell
  safety equivalence, rather than a finite Bool alone, consumes this history.

  Static candidate for Lean 4.33.1.  Lean/lake/native/audit/lease NOT RUN.
-/

noncomputable section
open Set

namespace RauzyN4.R148ActualBad1HelperSafety

open OriginalStopping
open OriginalContextCandidateGeometry
open R148EqualityTailData
open R148EqualityTailRealization
open R148AllHistoryContextSemantics
open R148BoundaryObserver
open R148BoundarySubsetData
open R148BoundarySubsetSemantics
open R148OrderedHistorySemantics
open R148OrderedContextStep
open R148GIOrderedHistoryData
open R148ActualWholeCellSafety
open R148ActualStoppingSourceSeed
open R148ActualSecondMacroStoppingCompletion
open R148CompleteStoppingClock
open R148ActualOriginalPredecessorOrder

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem row2355_diagonal_filter :
    (orderedContextFinset (2355 : Fin 3270)).filter
        (fun t => t.equalityId = (62 : Fin 128) ∧
          t.orderTag = orderEqual) =
      ({orderedTriple (62 : Fin 128) (95 : Fin 236) orderEqual} :
        Finset OrderedTriple) := by
  decide +kernel

private theorem boundary95_nonempty :
    (boundarySubset (95 : Fin 236)).Nonempty := by
  decide +kernel

private theorem boundary29_empty :
    boundarySubset (29 : Fin 236) = ∅ := by
  decide +kernel

private theorem boundary95_tail10 :
    boundaryTransition (boundaryTransition (95 : Fin 236) true) false =
      (29 : Fin 236) := by
  decide +kernel

private theorem boundary95_tail110 :
    boundaryTransition
        (boundaryTransition (boundaryTransition (95 : Fin 236) true) true)
        false = (29 : Fin 236) := by
  decide +kernel

/-! Necessary private all-history proof fragments from the accepted Bad2
safety bridge, with their statements and proofs unchanged. -/

private theorem diagonal_word_rebuild (u : PairWord) :
    DiagonalWord u →
      (u.map Prod.fst).map (fun b => (b, b)) = u := by
  induction u with
  | nil => intro _; rfl
  | cons a u ih =>
    intro hd
    have ha : a.1 = a.2 := hd a (by simp)
    have hu : DiagonalWord u := fun b hb => hd b (by simp [hb])
    have hhead : (a.1, a.1) = a := Prod.ext rfl ha
    simpa only [List.map_cons] using congrArg₂ List.cons hhead (ih hu)

private theorem rightWord_of_diagonal (u : PairWord) :
    DiagonalWord u → rightWord u = u := by
  induction u with
  | nil => intro _; rfl
  | cons a u ih =>
    intro hd
    have ha : a.1 = a.2 := hd a (by simp)
    have hu : DiagonalWord u := fun b hb => hd b (by simp [hb])
    have hhead : (a.2, a.2) = a := Prod.ext ha.symm rfl
    simpa only [rightWord, List.map_cons] using
      congrArg₂ List.cons hhead (ih hu)

private theorem diagonal_actual_trace (v : Blocks) :
    Trace zeroStateId (word v) zeroStateId := by
  let d : Digits := prefixRight (word v) R148ActualSecondMacroStoppingCompletion.zeroDigits
  have hd : Admissible d := by
    dsimp [d]
    exact word_zero_tail_admissible v
  obtain ⟨j, ht, hj⟩ :=
    actual_equal_prefix_trace hd hd rfl (word v).length
  have hcarry : intCarry 0 d d (word v).length = 0 := by
    induction (word v).length with
    | zero => rfl
    | succ n ih =>
      cases hbit : d n <;> simp [intCarry, ih, carryNext, hbit]
  have hphase : BinaryRuns.phaseRun d (word v).length = 0 := by
    dsimp [d]
    exact phaseRun_complete_word v R148ActualSecondMacroStoppingCompletion.zeroDigits
  have hstate : actualState d d (word v).length =
      (⟨0, 0, 0⟩ : NativeState) := by
    simp only [actualState, hcarry, hphase]
  have hjzero : j = zeroStateId := by
    have hn : nativeState j = nativeState zeroStateId := by
      calc
        nativeState j = actualState d d (word v).length := hj
        _ = (⟨0, 0, 0⟩ : NativeState) := hstate
        _ = nativeState zeroStateId := (native_zero_checked).symm
    have hinj : Function.Injective nativeState := by
      have h : ∀ i k : Fin 128, nativeState i = nativeState k → i = k := by
        decide +kernel
      exact h
    exact hinj hn
  have hpair : pairPrefixAt d d 0 (word v).length = word v := by
    have hself :
        rightWord (pairPrefixAt d d 0 (word v).length) = rightWord (word v) := by
      dsimp [d]
      simpa only [List.length_map] using
        (rightWord_actual_prefix_self (word v)
          (prefixRight (word v) R148ActualSecondMacroStoppingCompletion.zeroDigits) R148ActualSecondMacroStoppingCompletion.zeroDigits)
    calc
      pairPrefixAt d d 0 (word v).length =
          rightWord (pairPrefixAt d d 0 (word v).length) := by
            symm
            simp [rightWord, pairPrefixAt, List.map_ofFn, Function.comp_def]
      _ = rightWord (word v) := hself
      _ = word v := rightWord_of_diagonal (word v) (word_diagonal v)
  simpa only [hpair, hjzero] using ht

private theorem diagonal_order_equal (v : Blocks) :
    orderTagRead orderEqual (word v) = orderEqual := by
  rw [← diagonal_word_rebuild (word v) (word_diagonal v)]
  exact orderTagRead_diagonal orderEqual ((word v).map Prod.fst)

/-! Exact row-to-boundary binding for arbitrary actual complete blocks. -/

private theorem diagonal_boundary_of_fold
    (v : Blocks) (i : Fin 3270) (B : Fin 236)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = i)
    (hrow :
      ∀ t ∈ orderedContextFinset i,
        t.equalityId = (62 : Fin 128) →
        t.orderTag = orderEqual →
        t.boundaryId = B) :
    leftRun ((word v).map Prod.snd) = boundarySubset B := by
  have hnode :
      (⟨zeroStateId, leftRun ((word v).map Prod.snd), orderEqual⟩ :
        OrderedContextNode) ∈ orderedActualContext ((word v).map Prod.fst) := by
    apply (mem_orderedActualContext_iff _ _).mpr
    exact ⟨word v, rfl, diagonal_actual_trace v, rfl,
      diagonal_order_equal v⟩
  have hset :
      (⟨zeroStateId, leftRun ((word v).map Prod.snd), orderEqual⟩ :
        OrderedContextNode) ∈
        orderedContextSet
          (((word v).map Prod.fst).foldl orderedContextNext
            orderedInitialContextId) := by
    rw [ordered_rows_bind_all_histories]
    exact hnode
  rw [hfold] at hset
  change ∃ t ∈ orderedContextFinset i,
    orderedNodeOf t =
      (⟨zeroStateId, leftRun ((word v).map Prod.snd), orderEqual⟩ :
        OrderedContextNode) at hset
  obtain ⟨t, ht, hteq⟩ := hset
  have heq : t.equalityId = (62 : Fin 128) := by
    have h := congrArg OrderedContextNode.state hteq
    simpa [orderedNodeOf, zeroStateId] using h
  have hcmp : t.orderTag = orderEqual := by
    have h := congrArg OrderedContextNode.comparison hteq
    simpa [orderedNodeOf] using h
  have hB := hrow t ht heq hcmp
  have hboundary := congrArg OrderedContextNode.boundary hteq
  have hboundary' :
      leftRun ((word v).map Prod.snd) = boundarySubset t.boundaryId := by
    simpa [orderedNodeOf] using hboundary.symm
  simpa [hB] using hboundary'

/-! Bind the one Bad1 row to this very complete word's diagonal history. -/

private theorem diagonal_boundary_2355
    (p : Blocks)
    (hfold :
      ((word p).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2355 : Fin 3270)) :
    leftRun ((word p).map Prod.snd) = boundarySubset (95 : Fin 236) := by
  apply diagonal_boundary_of_fold p 2355 95 hfold
  intro t ht heq hcmp
  have hm : t ∈
      (orderedContextFinset (2355 : Fin 3270)).filter
        (fun s => s.equalityId = (62 : Fin 128) ∧
          s.orderTag = orderEqual) :=
    Finset.mem_filter.mpr ⟨ht, heq, hcmp⟩
  rw [row2355_diagonal_filter] at hm
  have hteq := Finset.mem_singleton.mp hm
  simpa only [orderedTriple] using congrArg OrderedTriple.boundaryId hteq

private theorem one_child_boundary_29
    (p : Blocks)
    (hfold :
      ((word p).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2355 : Fin 3270)) :
    leftRun ((word (p ++ [1])).map Prod.snd) =
      boundarySubset (29 : Fin 236) := by
  have htail : (word ([1] : Blocks)).map Prod.snd = [true, false] := rfl
  rw [word_append, List.map_append, htail]
  unfold leftRun
  rw [List.foldl_append]
  change leftPost (leftPost (leftRun ((word p).map Prod.snd)) true) false = _
  rw [diagonal_boundary_2355 p hfold, boundarySubset_step,
    boundarySubset_step, boundary95_tail10]

private theorem two_child_boundary_29
    (p : Blocks)
    (hfold :
      ((word p).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2355 : Fin 3270)) :
    leftRun ((word (p ++ [2])).map Prod.snd) =
      boundarySubset (29 : Fin 236) := by
  have htail : (word ([2] : Blocks)).map Prod.snd = [true, true, false] := rfl
  rw [word_append, List.map_append, htail]
  unfold leftRun
  rw [List.foldl_append]
  change leftPost
    (leftPost (leftPost (leftRun ((word p).map Prod.snd)) true) true) false = _
  rw [diagonal_boundary_2355 p hfold, boundarySubset_step,
    boundarySubset_step, boundarySubset_step, boundary95_tail110]

/-- The actual whole Bad1 parent is unsafe, without any length lower bound. -/
theorem actual_fold2355_whole_unsafe
    (p : Blocks)
    (hfold :
      ((word p).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2355 : Fin 3270)) :
    ¬ planeCell p ⊆ interior (planeTranslate 0) := by
  intro hsafe
  have hempty := (whole_planeCell_safe_iff_empty_boundary_history p).mp hsafe
  have hne : boundarySubset (95 : Fin 236) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp boundary95_nonempty
  exact hne ((diagonal_boundary_2355 p hfold).symm.trans hempty)

/-- The complete 10 child is whole-safe in the original actual open domain. -/
theorem actual_fold2355_one_child_whole_safe
    (p : Blocks)
    (hfold :
      ((word p).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2355 : Fin 3270)) :
    planeCell (p ++ [1]) ⊆ interior (planeTranslate 0) := by
  apply (whole_planeCell_safe_iff_empty_boundary_history (p ++ [1])).mpr
  exact (one_child_boundary_29 p hfold).trans boundary29_empty

/-- The complete 110 helper is whole-safe in the original actual open domain. -/
theorem actual_fold2355_two_child_whole_safe
    (p : Blocks)
    (hfold :
      ((word p).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2355 : Fin 3270)) :
    planeCell (p ++ [2]) ⊆ interior (planeTranslate 0) := by
  apply (whole_planeCell_safe_iff_empty_boundary_history (p ++ [2])).mpr
  exact (two_child_boundary_29 p hfold).trans boundary29_empty

/-! Every one-return extension is exactly at the next actual stopping layer.
This needs no caller-supplied stopping certificate for the parent. -/

private theorem stopsAt_append_at_own_length
    (p : Blocks) (i : Coloured.Colour) :
    StopsAt ((word p).length + 1) (p ++ [i]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [word_append]
    simp only [List.length_append, word, List.length_nil, List.append_nil,
      returnWord_length]
    omega
  · constructor
    · intro hnil
      have hlast : ([i] : Blocks) = [] :=
        (List.append_eq_nil_iff.mp hnil).2
      simp at hlast
    · intro hzero
      omega
  · intro hne
    have hdrop : (p ++ [i]).dropLast = p := by simp
    rw [hdrop]
    omega

/-- The actual trigger belongs to the whole-cell primitive-new domain. -/
theorem actual_fold2355_one_child_primitiveNew
    (p : Blocks)
    (hfold :
      ((word p).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2355 : Fin 3270)) :
    primitiveNew (interior (planeTranslate 0)) (word p).length (p ++ [1]) := by
  apply (primitiveNew_iff_explicit_prefix
    (interior (planeTranslate 0)) (word p).length
    (stopsAt_append_at_own_length p 1)).2
  exact ⟨p, 1, rfl, rfl, actual_fold2355_whole_unsafe p hfold,
    actual_fold2355_one_child_whole_safe p hfold⟩

/-- The actual helper belongs to the same whole-cell primitive-new domain. -/
theorem actual_fold2355_two_child_primitiveNew
    (p : Blocks)
    (hfold :
      ((word p).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2355 : Fin 3270)) :
    primitiveNew (interior (planeTranslate 0)) (word p).length (p ++ [2]) := by
  apply (primitiveNew_iff_explicit_prefix
    (interior (planeTranslate 0)) (word p).length
    (stopsAt_append_at_own_length p 2)).2
  exact ⟨p, 2, rfl, rfl, actual_fold2355_whole_unsafe p hfold,
    actual_fold2355_two_child_whole_safe p hfold⟩

/-- The actual 10 trigger precedes its 110 helper in the frozen original
length/complement order.  Its strictness already follows from lengths. -/
theorem actual_one_child_lt_two_child (p : Blocks) :
    actualPairWordLT (word (p ++ [1])) (word (p ++ [2])) := by
  apply Or.inl
  simp only [pairRightAddress, List.length_map, word_append,
    List.length_append, word, List.length_nil, List.append_nil,
    returnWord_length]
  omega

/-- All-q actual Bad1 entry point.  Only the actual complete parent and its
literal GI fold are inputs; no geometric or stopping premise is required. -/
theorem actual_bad1_primitive_new_and_later
    (p : Blocks)
    (hfold :
      ((word p).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2355 : Fin 3270)) :
    primitiveNew (interior (planeTranslate 0)) (word p).length (p ++ [1]) ∧
      primitiveNew (interior (planeTranslate 0)) (word p).length (p ++ [2]) ∧
      actualPairWordLT (word (p ++ [1])) (word (p ++ [2])) := by
  exact ⟨actual_fold2355_one_child_primitiveNew p hfold,
    actual_fold2355_two_child_primitiveNew p hfold,
    actual_one_child_lt_two_child p⟩

end RauzyN4.R148ActualBad1HelperSafety

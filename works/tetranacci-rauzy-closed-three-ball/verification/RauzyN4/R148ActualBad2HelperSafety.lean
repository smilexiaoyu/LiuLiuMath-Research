import RauzyN4.R148OrderedContextStep
import RauzyN4.R148ActualWholeCellSafety
import RauzyN4.R148ActualStoppingSourceSeed
import RauzyN4.R148ActualSecondMacroStoppingCompletion
import RauzyN4.R148CompleteStoppingClock
import RauzyN4.R148TraceInteriorPortals
import RauzyN4.R148ActualBad2HelperRealization

/-!
  Workspace-only final candidate for the actual whole-cell safety bridge at the
  two GI Bad2 roots.  The source deliberately uses the literal GI fold
  `orderedContextNext`, the actual all-history `Trace`, and the actual GJ
  whole-cell safety theorem.  It does not identify an L1 state with a
  boundary state by fiat.

  The four row filters and the two false transitions below are finite facts
  about the already accepted GI arrays.  The diagonal trace is constructed
  from `actual_equal_prefix_trace` with the actual zero continuation; no
  representative prefix or row witness is used in that construction.

  This is a static final candidate.  Lean/lake/native/audit/lease were not run.
-/

noncomputable section
open Set

namespace RauzyN4.R148ActualBad2HelperSafety

open OriginalStopping
open OriginalContextCandidateGeometry
open R148EqualityTailData
open R148EqualityTailRealization
open R148AllHistoryContextSemantics
open R148BoundaryObserver
open R148BoundarySubsetData
open R148OrderedHistorySemantics
open R148OrderedContextStep
open R148GIOrderedHistoryData
open R148ActualWholeCellSafety
open R148ActualStoppingSourceSeed
open R148ActualSecondMacroStoppingCompletion
open R148CompleteStoppingClock
open R148ActualBad2HelperRealization

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-! The finite GI facts used below.  A filter equality is used instead of a
universal proposition over `OrderedTriple`, so the proof is a closed finite
kernel computation over the actual row arrays. -/

private theorem row2472_diagonal_filter :
    (orderedContextFinset (2472 : Fin 3270)).filter
        (fun t => t.equalityId = (62 : Fin 128) ∧
          t.orderTag = orderEqual) =
      ({orderedTriple (62 : Fin 128) (113 : Fin 236) orderEqual} :
        Finset OrderedTriple) := by
  decide +kernel

private theorem row2460_diagonal_filter :
    (orderedContextFinset (2460 : Fin 3270)).filter
        (fun t => t.equalityId = (62 : Fin 128) ∧
          t.orderTag = orderEqual) =
      ({orderedTriple (62 : Fin 128) (47 : Fin 236) orderEqual} :
        Finset OrderedTriple) := by
  decide +kernel

private theorem row445_diagonal_filter :
    (orderedContextFinset (445 : Fin 3270)).filter
        (fun t => t.equalityId = (62 : Fin 128) ∧
          t.orderTag = orderEqual) =
      ({orderedTriple (62 : Fin 128) (29 : Fin 236) orderEqual} :
        Finset OrderedTriple) := by
  decide +kernel

private theorem row387_diagonal_filter :
    (orderedContextFinset (387 : Fin 3270)).filter
        (fun t => t.equalityId = (62 : Fin 128) ∧
          t.orderTag = orderEqual) =
      ({orderedTriple (62 : Fin 128) (29 : Fin 236) orderEqual} :
        Finset OrderedTriple) := by
  decide +kernel

private theorem ordered_next_2472_false :
    orderedContextNext (2472 : Fin 3270) false = (445 : Fin 3270) := by
  decide +kernel

private theorem ordered_next_2460_false :
    orderedContextNext (2460 : Fin 3270) false = (387 : Fin 3270) := by
  decide +kernel

private theorem boundary113_nonempty :
    (boundarySubset (113 : Fin 236)).Nonempty := by
  decide +kernel

private theorem boundary47_nonempty :
    (boundarySubset (47 : Fin 236)).Nonempty := by
  decide +kernel

private theorem boundary29_empty :
    boundarySubset (29 : Fin 236) = ∅ := by
  decide +kernel

/-! A diagonal complete word has a genuine actual trace ending at the actual
zero equality state.  The continuation is only used to invoke the existing
all-history theorem; its finite prefix is exactly the given complete word. -/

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

private theorem diagonal_boundary_2472
    (v : Blocks)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2472 : Fin 3270)) :
    leftRun ((word v).map Prod.snd) =
      boundarySubset (113 : Fin 236) := by
  apply diagonal_boundary_of_fold v 2472 113 hfold
  intro t ht heq hcmp
  have hm : t ∈
      (orderedContextFinset (2472 : Fin 3270)).filter
        (fun s => s.equalityId = (62 : Fin 128) ∧
          s.orderTag = orderEqual) :=
    Finset.mem_filter.mpr ⟨ht, heq, hcmp⟩
  rw [row2472_diagonal_filter] at hm
  have hteq := Finset.mem_singleton.mp hm
  simpa only [orderedTriple] using congrArg OrderedTriple.boundaryId hteq

private theorem diagonal_boundary_2460
    (v : Blocks)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2460 : Fin 3270)) :
    leftRun ((word v).map Prod.snd) =
      boundarySubset (47 : Fin 236) := by
  apply diagonal_boundary_of_fold v 2460 47 hfold
  intro t ht heq hcmp
  have hm : t ∈
      (orderedContextFinset (2460 : Fin 3270)).filter
        (fun s => s.equalityId = (62 : Fin 128) ∧
          s.orderTag = orderEqual) :=
    Finset.mem_filter.mpr ⟨ht, heq, hcmp⟩
  rw [row2460_diagonal_filter] at hm
  have hteq := Finset.mem_singleton.mp hm
  simpa only [orderedTriple] using congrArg OrderedTriple.boundaryId hteq

private theorem diagonal_boundary_445
    (v : Blocks)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (445 : Fin 3270)) :
    leftRun ((word v).map Prod.snd) =
      boundarySubset (29 : Fin 236) := by
  apply diagonal_boundary_of_fold v 445 29 hfold
  intro t ht heq hcmp
  have hm : t ∈
      (orderedContextFinset (445 : Fin 3270)).filter
        (fun s => s.equalityId = (62 : Fin 128) ∧
          s.orderTag = orderEqual) :=
    Finset.mem_filter.mpr ⟨ht, heq, hcmp⟩
  rw [row445_diagonal_filter] at hm
  have hteq := Finset.mem_singleton.mp hm
  simpa only [orderedTriple] using congrArg OrderedTriple.boundaryId hteq

private theorem diagonal_boundary_387
    (v : Blocks)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (387 : Fin 3270)) :
    leftRun ((word v).map Prod.snd) =
      boundarySubset (29 : Fin 236) := by
  apply diagonal_boundary_of_fold v 387 29 hfold
  intro t ht heq hcmp
  have hm : t ∈
      (orderedContextFinset (387 : Fin 3270)).filter
        (fun s => s.equalityId = (62 : Fin 128) ∧
          s.orderTag = orderEqual) :=
    Finset.mem_filter.mpr ⟨ht, heq, hcmp⟩
  rw [row387_diagonal_filter] at hm
  have hteq := Finset.mem_singleton.mp hm
  simpa only [orderedTriple] using congrArg OrderedTriple.boundaryId hteq

private theorem whole_unsafe_of_boundary_nonempty
    (v : Blocks) (B : Fin 236)
    (hboundary : leftRun ((word v).map Prod.snd) = boundarySubset B)
    (hB : (boundarySubset B).Nonempty) :
    ¬ planeCell v ⊆ interior (planeTranslate 0) := by
  intro hsafe
  have hempty := (whole_planeCell_safe_iff_empty_boundary_history v).mp hsafe
  have hne : boundarySubset B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hB
  exact hne (hboundary.symm.trans hempty)

private theorem whole_safe_of_boundary_empty
    (v : Blocks) (B : Fin 236)
    (hboundary : leftRun ((word v).map Prod.snd) = boundarySubset B)
    (hB : boundarySubset B = ∅) :
    planeCell v ⊆ interior (planeTranslate 0) := by
  apply (whole_planeCell_safe_iff_empty_boundary_history v).mpr
  exact hboundary.trans hB

/-! The four requested actual whole-cell conclusions.  They quantify over
arbitrary complete block lists; the only state premise is the literal GI fold. -/

theorem actual_fold2472_whole_unsafe
    (v : Blocks)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2472 : Fin 3270)) :
    ¬ planeCell v ⊆ interior (planeTranslate 0) := by
  apply whole_unsafe_of_boundary_nonempty v 113
    (diagonal_boundary_2472 v hfold)
  exact boundary113_nonempty

theorem actual_fold2460_whole_unsafe
    (v : Blocks)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2460 : Fin 3270)) :
    ¬ planeCell v ⊆ interior (planeTranslate 0) := by
  apply whole_unsafe_of_boundary_nonempty v 47
    (diagonal_boundary_2460 v hfold)
  exact boundary47_nonempty

private theorem append_zero_fold2472
    (v : Blocks)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2472 : Fin 3270)) :
    ((word (v ++ [0])).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (445 : Fin 3270) := by
  simp only [word_append, List.map_append, List.foldl_append, word,
    returnWord, List.map_cons, List.map_nil, List.append_nil,
    List.foldl_cons, List.foldl_nil]
  rw [hfold, ordered_next_2472_false]

private theorem append_zero_fold2460
    (v : Blocks)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2460 : Fin 3270)) :
    ((word (v ++ [0])).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (387 : Fin 3270) := by
  simp only [word_append, List.map_append, List.foldl_append, word,
    returnWord, List.map_cons, List.map_nil, List.append_nil,
    List.foldl_cons, List.foldl_nil]
  rw [hfold, ordered_next_2460_false]

theorem actual_fold2472_zero_child_whole_safe
    (v : Blocks)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2472 : Fin 3270)) :
    planeCell (v ++ [0]) ⊆ interior (planeTranslate 0) := by
  apply whole_safe_of_boundary_empty (v ++ [0]) 29
  · exact diagonal_boundary_445 (v ++ [0])
      (append_zero_fold2472 v hfold)
  · exact boundary29_empty

theorem actual_fold2460_zero_child_whole_safe
    (v : Blocks)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2460 : Fin 3270)) :
    planeCell (v ++ [0]) ⊆ interior (planeTranslate 0) := by
  apply whole_safe_of_boundary_empty (v ++ [0]) 29
  · exact diagonal_boundary_387 (v ++ [0])
      (append_zero_fold2460 v hfold)
  · exact boundary29_empty

/-! The source-seed/primitive-new consumer.  This keeps q arbitrary and uses
the actual stopping theorem, rather than adding a source predicate premise. -/

private theorem stopsAt_append_zero_of_own_length
    {q : ℕ} {v : Blocks}
    (hv : StopsAt q v) (hq : (word v).length = q) :
    StopsAt (q + 1) (v ++ [0]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [word_append]
    simp only [List.length_append, returnWord_length, word, List.length_cons,
      List.length_nil]
    omega
  · constructor
    · intro hnil
      have hlast : ([0] : Blocks) = [] :=
        (List.append_eq_nil_iff.mp hnil).2
      simp at hlast
    · intro hzero
      omega
  · intro hne
    have hdrop : (v ++ [0]).dropLast = v := by simp
    rw [hdrop, hq]
    omega

theorem actual_fold2472_zero_child_primitiveNew
    {q : ℕ} (v : Blocks)
    (hv : StopsAt q v)
    (hq : (word v).length = q)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2472 : Fin 3270)) :
    primitiveNew (interior (planeTranslate 0)) q (v ++ [0]) := by
  have hchild := stopsAt_append_zero_of_own_length hv hq
  apply (primitiveNew_iff_explicit_prefix
    (interior (planeTranslate 0)) q hchild).2
  exact ⟨v, 0, rfl, hq,
    actual_fold2472_whole_unsafe v hfold,
    actual_fold2472_zero_child_whole_safe v hfold⟩

theorem actual_fold2460_zero_child_primitiveNew
    {q : ℕ} (v : Blocks)
    (hv : StopsAt q v)
    (hq : (word v).length = q)
    (hfold :
      ((word v).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2460 : Fin 3270)) :
    primitiveNew (interior (planeTranslate 0)) q (v ++ [0]) := by
  have hchild := stopsAt_append_zero_of_own_length hv hq
  apply (primitiveNew_iff_explicit_prefix
    (interior (planeTranslate 0)) q hchild).2
  exact ⟨v, 0, rfl, hq,
    actual_fold2460_whole_unsafe v hfold,
    actual_fold2460_zero_child_whole_safe v hfold⟩

/-! The helper realization and the two actual safety bridges compose without
any caller-provided stopping, safety, or helper certificate.  The q-level is
the actual length of the requested complete parent. -/

theorem actual_bad2_unique_primitive_new_helper
    (p : Blocks)
    (hleft :
      R148Bad2HelperQuotientSemantics.bad2L1Fold ((word p).map Prod.fst) =
        (2472 : Fin 3270)) :
    ∃! b : Blocks,
      ActualBad2Helper p b ∧
        primitiveNew (interior (planeTranslate 0)) (word p).length (p ++ [0]) ∧
        primitiveNew (interior (planeTranslate 0)) (word p).length (b ++ [0]) := by
  have hstep :
      R148Bad2HelperQuotientData.bad2ActualOrderedContextNext =
        R148GIOrderedHistoryData.orderedContextNext := by
    funext i bit
    rfl
  obtain ⟨b, hb, huniq⟩ :=
    R148ActualBad2HelperRealization.actual_bad2_helper_existsUnique p hleft
  have hpStops : StopsAt (word p).length p := hb.sameStoppingLayer.1
  have hpPrimitive :=
    actual_fold2472_zero_child_primitiveNew p hpStops rfl (by
      simpa only [R148Bad2HelperQuotientSemantics.bad2L1Fold, hstep] using hleft)
  have hbStops : StopsAt (word p).length b := hb.sameStoppingLayer.2
  have hbFold :
      ((word b).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2460 : Fin 3270) := by
    simpa only [R148Bad2HelperQuotientSemantics.bad2L1Fold, hstep] using hb.rightL1
  have hbPrimitive :=
    actual_fold2460_zero_child_primitiveNew b hbStops hb.sameLength hbFold
  refine ⟨b, ⟨hb, hpPrimitive, hbPrimitive⟩, ?_⟩
  intro c hc
  exact huniq c hc.1

end RauzyN4.R148ActualBad2HelperSafety

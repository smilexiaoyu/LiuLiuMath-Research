import RauzyN4.R148ActualAdmittedWholeFrameAtlas
import RauzyN4.R148WholeCutFrameCertificates
import RauzyN4.R148ActualWholeCellSafety
import RauzyN4.R148TraceInteriorPortals

/-!
  Actual primitive-new cells supply the genuine diagonal unsafe-parent /
  safe-child guard needed by the existing symbolic 202-profile certificate.
  The actual guard theorem has no length bound.  The profile conclusion
  explicitly requires q >= 8 because the imported saturation entrance does.

  The output remains a symbolic whole-frame profile.  No identification with
  GP's 200 full-word models or the two owner macro models is asserted here.
  No finite enumeration is repeated and no diagonal guard is a caller input.

  Static Lean 4.33.1 candidate. Lean/lake/native/audit/lease NOT RUN.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualPrimitiveNewProfileEntrance

open OriginalStopping OriginalContextCandidateGeometry AffineCylinderInteriors
open R148EqualityTailData R148EqualityTailRealization
open R148AllHistoryContextSemantics R148BoundaryObserver R148BoundarySubsetData
open R148BoundarySubsetSemantics R148OrderedHistorySemantics
open R148OrderedContextStep R148GIOrderedHistoryData
open R148ActualWholeCellSafety R148ActualStoppingSourceSeed
open R148ActualSecondMacroStoppingCompletion R148CompleteStoppingClock
open R148ActualAllQPredecessorCutAtlas R148WholeCutFrameFinite
open R148WholeCutFrameData R148WholeCutFrameCertificates
open R148ActualAdmittedWholeFrameAtlas

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-! Necessary private actual diagonal-trace fragments, unchanged from the
frozen Bad1 safety source (and originally the accepted Bad2 safety pattern).
Their private status prevents cross-module calls. -/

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

private theorem actual_diagonal_endpoint (p : Blocks) :
    ∃ t ∈ orderedContextFinset
      (((word p).map Prod.fst).foldl orderedContextNext orderedInitialContextId),
      t.equalityId = zeroStateId ∧ t.orderTag = orderEqual ∧
        leftRun ((word p).map Prod.snd) = boundarySubset t.boundaryId := by
  have hnode :
      (⟨zeroStateId, leftRun ((word p).map Prod.snd), orderEqual⟩ :
        OrderedContextNode) ∈ orderedActualContext ((word p).map Prod.fst) := by
    apply (mem_orderedActualContext_iff _ _).mpr
    exact ⟨word p, rfl, diagonal_actual_trace p, rfl, diagonal_order_equal p⟩
  have hfinite :
      (⟨zeroStateId, leftRun ((word p).map Prod.snd), orderEqual⟩ :
        OrderedContextNode) ∈ orderedContextSet
          (((word p).map Prod.fst).foldl orderedContextNext
            orderedInitialContextId) := by
    rw [ordered_rows_bind_all_histories]
    exact hnode
  obtain ⟨t, ht, hteq⟩ := hfinite
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · simpa only [orderedNodeOf] using congrArg OrderedContextNode.state hteq
  · simpa only [orderedNodeOf] using congrArg OrderedContextNode.comparison hteq
  · simpa only [orderedNodeOf] using
      (congrArg OrderedContextNode.boundary hteq).symm

private theorem returnWord_right_bits (n : ℕ) :
    (returnWord n).map Prod.snd = rightReturnTail n := by
  rw [returnWord_eq_returnTail]
  exact returnTail_rightBits n

private theorem child_history_at_diagonal
    (p : Blocks) (c : Coloured.Colour) (B : Fin 236)
    (hB : leftRun ((word p).map Prod.snd) = boundarySubset B) :
    leftRun ((word (p ++ [c])).map Prod.snd) =
      boundaryRead (boundarySubset B) (rightReturnTail c.val) := by
  have htape : (word (p ++ [c])).map Prod.snd =
      (word p).map Prod.snd ++ rightReturnTail c.val := by
    rw [word_append, List.map_append]
    simp only [word, List.append_nil]
    rw [returnWord_right_bits]
  rw [htape]
  unfold leftRun boundaryRead
  rw [List.foldl_append]
  change (rightReturnTail c.val).foldl leftPost
    (leftRun ((word p).map Prod.snd)) = _
  rw [hB]

/-- Every actual primitive-new child supplies its actual diagonal GI endpoint
with unsafe-parent and whole-safe-child boundary predicates, at every q.
No table guard or caller geometry certificate is a premise. -/
theorem actual_primitive_new_has_diagonal_cut_guard
    (p : Blocks) (c : Coloured.Colour)
    (hnew : primitiveNew (interior (planeTranslate 0)) (word p).length (p ++ [c])) :
    ∃ t ∈ orderedContextFinset
      (((word p).map Prod.fst).foldl orderedContextNext orderedInitialContextId),
      diagonalCutEndpoint t ∧
        R148EPActualPredicateBridge.wholeSafe t.boundaryId
          (rightReturnTail c.val) := by
  obtain ⟨t, ht, heq, hcmp, hB⟩ := actual_diagonal_endpoint p
  have hdrop : (p ++ [c]).dropLast = p := by simp
  have hancestor : cutAncestor (word p).length (p ++ [c]) = p := by
    unfold cutAncestor
    rw [hdrop, if_pos rfl]
  have hparentUnsafe : ¬ planeCell p ⊆ interior (planeTranslate 0) := by
    intro hsafe
    apply hnew.2.2
    change planeCell (cutAncestor (word p).length (p ++ [c])) ⊆ _
    rw [hancestor]
    exact hsafe
  have hnonemptyId : t.boundaryId ≠ emptyBoundaryId := by
    intro hzero
    apply hparentUnsafe
    apply (whole_planeCell_safe_iff_empty_boundary_history p).mpr
    rw [hB, hzero]
    exact empty_subset_eq_empty
  have hsafeHistory :=
    (whole_planeCell_safe_iff_empty_boundary_history (p ++ [c])).mp hnew.2.1
  have hsafe : R148EPActualPredicateBridge.wholeSafe t.boundaryId
      (rightReturnTail c.val) := by
    apply R148EPActualPredicateBridge.wholeSafe_iff_empty_belief.mpr
    exact (child_history_at_diagonal p c t.boundaryId hB).symm.trans hsafeHistory
  exact ⟨t, ht, ⟨heq, hcmp, hnonemptyId⟩, hsafe⟩

/-- The existing symbolic 202-profile certificate now consumes only actual
primitive-new geometry.  The saturation range q >= 8 is explicit; this is
not an all-q identification with the literal GP good-profile attachments. -/
theorem actual_primitive_new_attachment_has_symbolic_profile
    (q : ℕ) (a : Blocks) (hq : 8 ≤ q)
    (hnew : primitiveNew (interior (planeTranslate 0)) q a) :
    ∃ p : Blocks, ∃ c : Coloured.Colour, ∃ i : ProfileId,
      (word p).length = q ∧ a = p ++ [c] ∧ c = profileColour i ∧
      planeCell a ∩ actualOrdinaryPredecessorUnionAt q a =
        wordHomeomorph (word p) ''
          (frameCarrier (childCutFrame (profileColour i).val) ∩
            frameUnion (profileOldFrames i)) := by
  obtain ⟨p, c, hp, ha, hattachment⟩ :=
    all_q_actual_primitive_new_attachment_eq_admitted_whole_frames q a hnew
  have hnewChild : primitiveNew (interior (planeTranslate 0))
      (word p).length (p ++ [c]) := by
    rw [hp, ← ha]
    exact hnew
  have hdiag := actual_primitive_new_has_diagonal_cut_guard p c hnewChild
  obtain ⟨i, hframes, hcolour⟩ :=
    arbitrary_history_whole_family_exact ((word p).map Prod.fst) c
      (by simp only [List.length_map]; omega)
      (by simpa only [rawRead] using hdiag)
  have hframes' : cutFrameFinset
      (((word p).map Prod.fst).foldl orderedContextNext orderedInitialContextId) c =
        profileOldFrames i := by
    simpa only [rawRead] using hframes
  refine ⟨p, c, i, hp, ha, hcolour, ?_⟩
  rw [← hcolour, ← hframes']
  exact hattachment

end RauzyN4.R148ActualPrimitiveNewProfileEntrance

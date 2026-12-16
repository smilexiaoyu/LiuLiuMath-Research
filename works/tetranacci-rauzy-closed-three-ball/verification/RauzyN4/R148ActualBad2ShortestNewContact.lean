import RauzyN4.R148ActualBad2HelperRealization
import RauzyN4.R148ActualCutFrameContactAdmissionV2

/-!
UNCOMPILED WORKSPACE CANDIDATE.  No Lean/lake/native/audit/lease run.

The public target classifies actual primitive-new whole cells of the shortest
possible length contacting an actual Bad2 helper zero child.  It consumes the
actual helper record, the actual new-domain predicate, the precise word length
and an actual whole-cell contact.  No contact classifier or finite endpoint
list is a caller premise.

The endpoint census and the integer contact-admission bridge retain every
infinite tail.  Exact word length forces n=0 before a finite kernel reduction
of row2460.  The two remaining endpoint frames identify actual Blocks labels
by equality of entire normalized cells and stopping-layer non-invasion.

Only the base R148WholeCutFrameFinite module is used.  The generated 900/1116
tables, the nine-contact readback, bounded histories and topology labels are
not inputs.  GQ and contact-admission dependencies remain unaccepted until
the owning root completes its native run.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualBad2ShortestNewContact

open OriginalStopping AffineCylinderInteriors R148CarryCoordinates
open R148EqualityTailData R148GIOrderedHistoryData R148OrderedContextStep
open R148ActualMacroPredecessorNormalization R148ActualStoppingLayerHit
open R148ActualStoppingSourceSeed R148ActualBad2HelperRealization
open R148ActualOrderedEndpointWholeCell R148ActualAllQPredecessorCutAtlas
open R148WholeCutFrameFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private abbrev GI := R148GIOrderedHistoryData.OrderedTriple

private def requesterEndpoint : GI :=
  orderedTriple 43 113 R148OrderedHistorySemantics.orderGreater

private def helperEndpoint : GI :=
  orderedTriple 62 47 R148OrderedHistorySemantics.orderEqual

private def shortestNewContactPredicate (t : GI) : Prop :=
  R148EPActualPredicateBridge.wholeSafe t.boundaryId
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail 0) ∧
    ¬ R148EPActualPredicateBridge.oldSeed t.boundaryId
      (rightPhaseAt t.equalityId)
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail 0) ∧
    contactRelevant (childCutFrame 0) (endpointCutFrame t 0)

private instance shortestNewContactPredicate_decidable (t : GI) :
    Decidable (shortestNewContactPredicate t) := by
  unfold shortestNewContactPredicate R148EPActualPredicateBridge.oldSeed
    R148EPActualPredicateBridge.wholeSafe
  infer_instance

/-- This filters the genuine entire row, rather than checking only two
chosen candidates or taking a nine-leaf archived list as an input. -/
private def shortestNewContactEndpoints : Finset GI :=
  (orderedContextFinset (2460 : Fin 3270)).filter shortestNewContactPredicate

private theorem shortest_new_contact_endpoints_exact :
    shortestNewContactEndpoints = {requesterEndpoint, helperEndpoint} := by
  decide +kernel

private theorem shortest_new_contact_endpoint_classification
    (t : GI)
    (ht : t ∈ orderedContextFinset (2460 : Fin 3270))
    (hsafe : R148EPActualPredicateBridge.wholeSafe t.boundaryId
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail 0))
    (hseed : ¬ R148EPActualPredicateBridge.oldSeed t.boundaryId
      (rightPhaseAt t.equalityId)
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail 0))
    (hcontact : contactRelevant (childCutFrame 0) (endpointCutFrame t 0)) :
    t = requesterEndpoint ∨ t = helperEndpoint := by
  have hmem : t ∈ shortestNewContactEndpoints :=
    Finset.mem_filter.mpr ⟨ht, hsafe, hseed, hcontact⟩
  rw [shortest_new_contact_endpoints_exact] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private theorem requester_endpoint_offset :
    endpointCutOffset requesterEndpoint 0 = helperNativeH := by
  decide +kernel

private theorem helper_endpoint_offset :
    endpointCutOffset helperEndpoint 0 = (0 : Z4) := by
  decide +kernel

private theorem integerM_zero_local : integerM (0 : Z4) = 0 := by
  ext i
  fin_cases i <;> simp [integerM, mass]

private theorem integerM_injective_local : Function.Injective integerM := by
  intro u v h
  simpa only [inverseIntegerM_integerM] using congrArg inverseIntegerM h

private theorem integerM_iterate_zero_local (n : ℕ) :
    (integerM^[n]) (0 : Z4) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, integerM_zero_local]

private theorem inverseIntegerM_zero_local : inverseIntegerM (0 : Z4) = 0 := by
  apply integerM_injective_local
  simp only [integerM_inverseIntegerM, integerM_zero_local]

private theorem inverseIntegerM_iterate_zero_local (n : ℕ) :
    (inverseIntegerM^[n]) (0 : Z4) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, inverseIntegerM_zero_local]

private theorem integerM_neg_local (q : Z4) :
    integerM (-q) = -integerM q := by
  ext i
  fin_cases i <;> simp [integerM, mass] <;> ring

private theorem inverseIntegerM_neg_local (q : Z4) :
    inverseIntegerM (-q) = -inverseIntegerM q := by
  apply integerM_injective_local
  simp only [integerM_inverseIntegerM, integerM_neg_local]

private theorem inverseIntegerM_iterate_neg_local (n : ℕ) (q : Z4) :
    (inverseIntegerM^[n]) (-q) = -(inverseIntegerM^[n]) q := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply', ih, inverseIntegerM_neg_local]

private theorem append_zero_word (p : Blocks) :
    word (p ++ [0]) = word p ++ returnWord 0 := by
  rw [word_append]
  simp only [word, List.append_nil, Fin.val_zero]

private theorem append_zero_length (p : Blocks) :
    (word (p ++ [0])).length = (word p).length + 1 := by
  rw [append_zero_word, List.length_append, returnWord_length]

private theorem append_zero_shift (p : Blocks) :
    wordShift (word (p ++ [0])) = wordShift (word p) := by
  rw [append_zero_word, R148ActualStoppingPairAdmissionBridge.wordShift_append]
  have hz : wordShift (returnWord 0) = (0 : Z4) := by decide +kernel
  rw [hz, integerM_iterate_zero_local, add_zero]

private theorem append_zero_stopsAt_succ (p : Blocks) :
    StopsAt ((word p).length + 1) (p ++ [0]) := by
  have hdrop : (p ++ [(0 : Coloured.Colour)]).dropLast = p := by
    rw [List.dropLast_append_of_ne_nil (by simp)]
    simp
  refine ⟨?_, by simp, ?_⟩
  · exact le_of_eq (append_zero_length p).symm
  · intro _
    rw [hdrop]
    exact Nat.lt_succ_self _

private theorem reverse_parent_offset
    (p b : Blocks) (hb : ActualBad2Helper p b) :
    normalizedOffset (word b) (word p) = helperNativeH := by
  have hoff := hb.nativeParentFrame
  unfold normalizedOffset at hoff ⊢
  rw [hb.sameLength]
  calc
    (inverseIntegerM^[(word p).length])
        (wordShift (word p) - wordShift (word b)) =
      (inverseIntegerM^[(word p).length])
        (-(wordShift (word b) - wordShift (word p))) := by
          congr 1
          abel
    _ = -(inverseIntegerM^[(word p).length])
        (wordShift (word b) - wordShift (word p)) :=
      inverseIntegerM_iterate_neg_local _ _
    _ = helperNativeH := by
      rw [hoff]
      simp

private theorem requester_zero_child_offset
    (p b : Blocks) (hb : ActualBad2Helper p b) :
    normalizedOffset (word b) (word (p ++ [0])) = helperNativeH := by
  have hframe : normalizedOffset (word b) (word (p ++ [0])) =
      normalizedOffset (word b) (word p) := by
    unfold normalizedOffset
    rw [append_zero_shift]
  exact hframe.trans (reverse_parent_offset p b hb)

private theorem helper_zero_child_offset (b : Blocks) :
    normalizedOffset (word b) (word (b ++ [0])) = (0 : Z4) := by
  unfold normalizedOffset
  rw [append_zero_shift, sub_self, inverseIntegerM_iterate_zero_local]

private theorem stopping_label_eq_of_whole_eq
    (q : ℕ) (a b : Blocks)
    (ha : StopsAt q a) (hb : StopsAt q b)
    (hwhole : planeCell a = planeCell b) : a = b := by
  by_contra hne
  obtain ⟨x, hx⟩ := (planeCell_interior_isPathConnected a).nonempty
  have hxa : x ∈ planeCell a := interior_subset hx
  have hxb : x ∈ planeCell b := hwhole ▸ hxa
  exact Set.disjoint_left.mp
    (stopping_layer_non_invasion q a b
      ((mem_stoppingWords q a).mpr ha) ((mem_stoppingWords q b).mpr hb) hne)
    hx hxb

private theorem requester_label_of_endpoint
    (p b v : Blocks) (hb : ActualBad2Helper p b)
    (hcell : ActualEndpointCompleteCell b requesterEndpoint 0 v) :
    v = p ++ [0] := by
  have hle : (word b).length ≤ (word (p ++ [0])).length := by
    rw [append_zero_length, hb.sameLength]
    omega
  have hwhole : planeCell v = planeCell (p ++ [0]) := by
    rw [hcell.whole, planeCell_eq_normalized_image b (p ++ [0]) hle]
    unfold endpointCutCarrier normalizedCell
    rw [requester_endpoint_offset, requester_zero_child_offset p b hb,
      append_zero_length, hb.sameLength]
    simp only [Nat.add_sub_cancel_left]
  have hpstop : StopsAt ((word b).length + 1) (p ++ [0]) := by
    simpa only [hb.sameLength] using append_zero_stopsAt_succ p
  exact stopping_label_eq_of_whole_eq ((word b).length + 1) v (p ++ [0])
    hcell.complete hpstop hwhole

private theorem helper_label_of_endpoint
    (b v : Blocks)
    (hcell : ActualEndpointCompleteCell b helperEndpoint 0 v) :
    v = b ++ [0] := by
  have hle : (word b).length ≤ (word (b ++ [0])).length := by
    rw [append_zero_length]
    omega
  have hwhole : planeCell v = planeCell (b ++ [0]) := by
    rw [hcell.whole, planeCell_eq_normalized_image b (b ++ [0]) hle]
    unfold endpointCutCarrier normalizedCell
    rw [helper_endpoint_offset, helper_zero_child_offset, append_zero_length]
    simp only [Nat.add_sub_cancel_left]
  exact stopping_label_eq_of_whole_eq ((word b).length + 1) v (b ++ [0])
    hcell.complete (append_zero_stopsAt_succ b) hwhole

/-- At the shortest new-cell length, the helper zero child contacts only
the actual requester zero child and itself.  The exact length premise is
essential: longer primitive-new contacts are outside this theorem. -/
theorem actual_bad2_shortest_primitive_new_contact
    (p b v : Blocks) (hb : ActualBad2Helper p b)
    (hnew : primitiveNew (interior (planeTranslate 0)) (word p).length v)
    (hlen : (word v).length = (word p).length + 1)
    (hcontact : (planeCell (b ++ [0]) ∩ planeCell v).Nonempty) :
    v = p ++ [0] ∨ v = b ++ [0] := by
  have hvstop : StopsAt ((word b).length + 1) v := by
    simpa only [hb.sameLength] using hnew.1
  obtain ⟨t, ht, n, _, hcell⟩ :=
    actual_child_whole_contact_has_ordered_endpoint b 0 v hvstop hcontact
  have hnzero : n = 0 := by
    have hlenCell := hcell.length
    rw [hb.sameLength] at hlenCell
    omega
  subst n
  have hstep : R148Bad2HelperQuotientData.bad2ActualOrderedContextNext =
      R148GIOrderedHistoryData.orderedContextNext := by
    funext i bit
    rfl
  have hbFold : ((word b).map Prod.fst).foldl orderedContextNext
      orderedInitialContextId = (2460 : Fin 3270) := by
    simpa only [R148Bad2HelperQuotientSemantics.bad2L1Fold, hstep]
      using hb.rightL1
  have htRow : t ∈ orderedContextFinset (2460 : Fin 3270) := by
    simpa only [actualOrderedRow, hbFold] using ht
  have hsafe : R148EPActualPredicateBridge.wholeSafe t.boundaryId
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail 0) :=
    hcell.safe.mp hnew.2.1
  have hnotSeed : ¬ R148EPActualPredicateBridge.oldSeed t.boundaryId
      (rightPhaseAt t.equalityId)
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail 0) := by
    intro hseed
    apply hnew.2.2
    simpa only [hb.sameLength] using hcell.seed.mpr hseed
  have hframe : contactRelevant (childCutFrame 0) (endpointCutFrame t 0) :=
    R148ActualCutFrameContactAdmissionV2.contactRelevant_of_actual_endpoint
      b 0 t 0 v hcell hcontact
  rcases shortest_new_contact_endpoint_classification t htRow hsafe
      hnotSeed hframe with hrequester | hhelper
  · subst t
    exact Or.inl (requester_label_of_endpoint p b v hb hcell)
  · subst t
    exact Or.inr (helper_label_of_endpoint b v hcell)

end RauzyN4.R148ActualBad2ShortestNewContact

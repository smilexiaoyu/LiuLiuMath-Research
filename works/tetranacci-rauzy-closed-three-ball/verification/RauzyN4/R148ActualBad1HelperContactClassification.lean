import RauzyN4.R148ActualBad1HelperSafety
import RauzyN4.R148ActualAllQPredecessorCutAtlas
import RauzyN4.R148WholeCutFrameFinite
import RauzyN4.R148ActualCutFrameContactAdmissionV2

/-!
  Complete actual primitive-new contact classification for the Bad1 helper.

  The finite filter starts with every legal return of every triple in the
  entire actual GI row2355.  Its five-element right side is a closed kernel
  computation, not a caller classifier or an archived contact list premise.

  GQ supplies the endpoint of each genuine actual whole-cell contact.  Its
  actual safety and source-seed fields put that endpoint into the finite
  new-domain filter.  Integer contact admission supplies the final filter
  predicate.  The two non-diagonal endpoints retain their actual word order;
  the three diagonal endpoints are identified as actual Blocks labels using
  entire normalized cells and stopping-layer non-invasion.

  Static source for Lean 4.33.1.  Lean/lake/native/audit/lease NOT RUN.
  No 900/1116 data module, bounded history, or representative word is used.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualBad1HelperContactClassification

open OriginalStopping AffineCylinderInteriors R148CarryCoordinates
open R148EqualityTailData R148GIOrderedHistoryData R148OrderedContextStep
open R148ActualMacroPredecessorNormalization R148ActualStoppingLayerHit
open R148ActualStoppingSourceSeed R148ActualOriginalPredecessorOrder
open R148ActualOrderedEndpointWholeCell R148ActualAllQPredecessorCutAtlas
open R148WholeCutFrameFinite

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private abbrev GI := R148GIOrderedHistoryData.OrderedTriple
private abbrev Endpoint := R148WholeCutFrameFinite.EndpointCompletion

private def shorterEndpoint : GI :=
  orderedTriple 0 70 R148OrderedHistorySemantics.orderGreater

private def earlierEndpoint : GI :=
  orderedTriple 36 120 R148OrderedHistorySemantics.orderGreater

private def diagonalEndpoint : GI :=
  orderedTriple 62 95 R148OrderedHistorySemantics.orderEqual

private def helperNewContactPredicate (e : Endpoint) : Prop :=
  R148EPActualPredicateBridge.wholeSafe e.1.boundaryId
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail e.2.val) ∧
    ¬ R148EPActualPredicateBridge.oldSeed e.1.boundaryId
      (rightPhaseAt e.1.equalityId)
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail e.2.val) ∧
    contactRelevant (childCutFrame 2) (endpointCutFrame e.1 e.2.val)

private instance helperNewContactPredicate_decidable (e : Endpoint) :
    Decidable (helperNewContactPredicate e) := by
  unfold helperNewContactPredicate R148EPActualPredicateBridge.oldSeed
    R148EPActualPredicateBridge.wholeSafe
  infer_instance

/-- The domain contains all 56 legal whole completions before filtering. -/
private def helperNewContactEndpoints : Finset Endpoint :=
  (endpointCompletions (2355 : Fin 3270)).filter helperNewContactPredicate

private theorem helper_new_contact_endpoints_exact :
    helperNewContactEndpoints =
      {(shorterEndpoint, (0 : Fin 4)),
       (earlierEndpoint, (1 : Fin 4)),
       (diagonalEndpoint, (1 : Fin 4)),
       (diagonalEndpoint, (2 : Fin 4)),
       (diagonalEndpoint, (3 : Fin 4))} := by
  decide +kernel

private theorem helper_new_contact_endpoint_classification
    (t : GI) (n : ℕ)
    (ht : t ∈ orderedContextFinset (2355 : Fin 3270))
    (hn : n + (rightPhaseAt t.equalityId).val < 4)
    (hsafe : R148EPActualPredicateBridge.wholeSafe t.boundaryId
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail n))
    (hseed : ¬ R148EPActualPredicateBridge.oldSeed t.boundaryId
      (rightPhaseAt t.equalityId)
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail n))
    (hcontact : contactRelevant (childCutFrame 2) (endpointCutFrame t n)) :
    (t = shorterEndpoint ∧ n = 0) ∨
      (t = earlierEndpoint ∧ n = 1) ∨
      (t = diagonalEndpoint ∧ n = 1) ∨
      (t = diagonalEndpoint ∧ n = 2) ∨
      (t = diagonalEndpoint ∧ n = 3) := by
  have hn4 : n < 4 := by omega
  let k : Fin 4 := ⟨n, hn4⟩
  have hmem : (t, k) ∈ helperNewContactEndpoints := by
    apply Finset.mem_filter.mpr
    refine ⟨(mem_endpointCompletions (2355 : Fin 3270) t k).mpr ?_, ?_⟩
    · exact ⟨ht, hn⟩
    · exact ⟨hsafe, hseed, hcontact⟩
  rw [helper_new_contact_endpoints_exact] at hmem
  have hcases :
      (t, k) = (shorterEndpoint, (0 : Fin 4)) ∨
        (t, k) = (earlierEndpoint, (1 : Fin 4)) ∨
        (t, k) = (diagonalEndpoint, (1 : Fin 4)) ∨
        (t, k) = (diagonalEndpoint, (2 : Fin 4)) ∨
        (t, k) = (diagonalEndpoint, (3 : Fin 4)) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · exact Or.inl ⟨congrArg Prod.fst h0,
      congrArg (fun e : Endpoint => e.2.val) h0⟩
  · exact Or.inr (Or.inl ⟨congrArg Prod.fst h1,
      congrArg (fun e : Endpoint => e.2.val) h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨congrArg Prod.fst h2,
      congrArg (fun e : Endpoint => e.2.val) h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg Prod.fst h3,
      congrArg (fun e : Endpoint => e.2.val) h3⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨congrArg Prod.fst h4,
      congrArg (fun e : Endpoint => e.2.val) h4⟩)))

private theorem inverse_iterate_integerM_local (n : ℕ) (q : Z4) :
    (inverseIntegerM^[n]) ((integerM^[n]) q) = q := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply' integerM,
        Function.iterate_succ_apply inverseIntegerM,
        inverseIntegerM_integerM, ih]

private theorem word_append_colour (p : Blocks) (c : Coloured.Colour) :
    word (p ++ [c]) = word p ++ returnWord c.val := by
  rw [word_append]
  simp only [word, List.append_nil]

private theorem append_colour_length (p : Blocks) (c : Coloured.Colour) :
    (word (p ++ [c])).length = (word p).length + (c.val + 1) := by
  rw [word_append_colour, List.length_append, returnWord_length]

private theorem append_colour_stopsAt_succ
    (p : Blocks) (c : Coloured.Colour) :
    StopsAt ((word p).length + 1) (p ++ [c]) := by
  have hdrop : (p ++ [c]).dropLast = p := by
    rw [List.dropLast_append_of_ne_nil (by simp)]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [append_colour_length]
    omega
  · constructor
    · intro hnil
      have hlast : ([c] : Blocks) = [] := (List.append_eq_nil_iff.mp hnil).2
      simp at hlast
    · intro hzero
      omega
  · intro _
    rw [hdrop]
    exact Nat.lt_succ_self _

private theorem append_colour_offset (p : Blocks) (c : Coloured.Colour) :
    normalizedOffset (word p) (word (p ++ [c])) =
      wordShift (returnWord c.val) := by
  rw [word_append_colour]
  unfold normalizedOffset
  rw [R148ActualStoppingPairAdmissionBridge.wordShift_append]
  rw [show wordShift (word p) +
      (integerM^[(word p).length]) (wordShift (returnWord c.val)) -
      wordShift (word p) =
      (integerM^[(word p).length]) (wordShift (returnWord c.val)) by abel]
  exact inverse_iterate_integerM_local _ _

private theorem diagonal_endpoint_offset (n : ℕ) :
    endpointCutOffset diagonalEndpoint n = wordShift (returnWord n) := by
  have hz : toNative (carryAt (62 : Fin 128)) = (0 : Z4) := by
    decide +kernel
  change -toNative (carryAt (62 : Fin 128)) + wordShift (returnWord n) = _
  rw [hz, neg_zero, zero_add]

private theorem stopping_label_eq_of_whole_eq
    (q : ℕ) (v a : Blocks) (hv : StopsAt q v) (ha : StopsAt q a)
    (hwhole : planeCell v = planeCell a) : v = a := by
  by_contra hne
  obtain ⟨x, hx⟩ := (planeCell_interior_isPathConnected v).nonempty
  have hxv : x ∈ planeCell v := interior_subset hx
  have hxa : x ∈ planeCell a := hwhole ▸ hxv
  exact Set.disjoint_left.mp
    (stopping_layer_non_invasion q v a
      ((mem_stoppingWords q v).mpr hv) ((mem_stoppingWords q a).mpr ha) hne)
    hx hxa

/-- A zero-carry diagonal endpoint identifies the entire actual child label. -/
private theorem diagonal_label_of_endpoint
    (p v : Blocks) (c : Coloured.Colour)
    (hcell : ActualEndpointCompleteCell p diagonalEndpoint c.val v) :
    v = p ++ [c] := by
  have hle : (word p).length ≤ (word (p ++ [c])).length := by
    rw [append_colour_length]
    omega
  have hwhole : planeCell v = planeCell (p ++ [c]) := by
    rw [hcell.whole, planeCell_eq_normalized_image p (p ++ [c]) hle]
    unfold endpointCutCarrier normalizedCell
    rw [diagonal_endpoint_offset, append_colour_offset, append_colour_length]
    simp only [Nat.add_sub_cancel_left]
  exact stopping_label_eq_of_whole_eq ((word p).length + 1) v (p ++ [c])
    hcell.complete (append_colour_stopsAt_succ p c) hwhole

private theorem two_child_lt_three_child (p : Blocks) :
    actualPairWordLT (word (p ++ [2])) (word (p ++ [3])) := by
  apply Or.inl
  simp only [pairRightAddress, List.length_map, append_colour_length]
  omega

private theorem append_final_colour_eq
    {p a : Blocks} {c d : Coloured.Colour}
    (h : p ++ [c] = a ++ [d]) : c = d := by
  have hlast := congrArg (fun w : Blocks => w.getLast?) h
  rw [List.getLast?_append_cons, List.getLast?_append_cons] at hlast
  change some c = some d at hlast
  exact Option.some.inj hlast

/-- All actual primitive-new cells contacting a Bad1 helper are earlier than
its requester, the requester, the helper itself, or the actual 1110 child.
The last case is strictly later and has neither possible helper final colour.
Only the actual GI fold and actual new-domain/contact facts are inputs. -/
theorem actual_bad1_helper_primitive_new_contact_classification
    (p : Blocks)
    (hfold :
      ((word p).map Prod.fst).foldl orderedContextNext
        orderedInitialContextId = (2355 : Fin 3270))
    (v : Blocks)
    (hnew : primitiveNew (interior (planeTranslate 0)) (word p).length v)
    (hcontact : (planeCell (p ++ [2]) ∩ planeCell v).Nonempty) :
    actualPairWordLT (word v) (word (p ++ [1])) ∨
      v = p ++ [1] ∨
      v = p ++ [2] ∨
      (v = p ++ [3] ∧
        actualPairWordLT (word (p ++ [2])) (word v) ∧
        (∀ a : Blocks, v ≠ a ++ [2]) ∧
        (∀ a : Blocks, v ≠ a ++ [0])) := by
  obtain ⟨t, ht, n, hn, hcell⟩ :=
    actual_child_whole_contact_has_ordered_endpoint p 2 v hnew.1 hcontact
  have htRow : t ∈ orderedContextFinset (2355 : Fin 3270) := by
    simpa only [actualOrderedRow, hfold] using ht
  have hsafe : R148EPActualPredicateBridge.wholeSafe t.boundaryId
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail n) :=
    hcell.safe.mp hnew.2.1
  have hnotSeed : ¬ R148EPActualPredicateBridge.oldSeed t.boundaryId
      (rightPhaseAt t.equalityId)
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail n) := by
    intro hseed
    exact hnew.2.2 (hcell.seed.mpr hseed)
  have hframe : contactRelevant (childCutFrame 2) (endpointCutFrame t n) :=
    R148ActualCutFrameContactAdmissionV2.contactRelevant_of_actual_endpoint
      p 2 t n v hcell hcontact
  rcases helper_new_contact_endpoint_classification t n htRow hn hsafe
      hnotSeed hframe with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ((hcell.order 1).mpr (by
      unfold R148ActualOrderedEndpointWholeCell.endpointBefore
      decide +kernel))
  · exact Or.inl ((hcell.order 1).mpr (by
      unfold R148ActualOrderedEndpointWholeCell.endpointBefore
      decide +kernel))
  · exact Or.inr (Or.inl (diagonal_label_of_endpoint p v 1 hcell))
  · exact Or.inr (Or.inr (Or.inl (diagonal_label_of_endpoint p v 2 hcell)))
  · have hv : v = p ++ [3] := diagonal_label_of_endpoint p v 3 hcell
    refine Or.inr (Or.inr (Or.inr ⟨hv, ?_, ?_, ?_⟩))
    · rw [hv]
      exact two_child_lt_three_child p
    · intro a heq
      have hc : (3 : Coloured.Colour) = 2 :=
        append_final_colour_eq (hv.symm.trans heq)
      exact (by decide : (3 : Coloured.Colour) ≠ 2) hc
    · intro a heq
      have hc : (3 : Coloured.Colour) = 0 :=
        append_final_colour_eq (hv.symm.trans heq)
      exact (by decide : (3 : Coloured.Colour) ≠ 0) hc

end RauzyN4.R148ActualBad1HelperContactClassification

import RauzyN4.R148ActualOriginalPredecessorOrder
import RauzyN4.R148EPActualPredicateBridge
import RauzyN4.R148ActualSecondMacroNeighbourCanonical
import RauzyN4.R148ActualSecondMacroCompleteContactAtlas

/-!
Actual full-word predecessor filtering at cut 1. The whole-safe DFA,
old-seed split at the real phase at time 14, and original order are computed
from each arbitrary complete original word. No endpoint table, candidate193,
or literal61 membership is a premise. The genuine all-address whole-contact
necessity theorem reduces any actual contact to the already certified forty
words; a closed kernel check retains exactly the twelve old words.

This identifies the WHOLE attachment of this actual safe/old/order predicate.
It does not identify the global predicate domain with the frozen 61 words,
prove all two-hop ownership profiles, or prove a local fundamental-group map
zero. The ZERO descriptor centre is literal secondMacroNew1 (index 9).
-/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualSecondMacroPredecessorFiltering
open OriginalStopping BinaryRuns
open R148AllHistoryContextSemantics
open R148BoundarySubsetData R148BoundarySubsetSemantics
open R148ActualSecondMacroLiteralCells
open R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroNeighbourCanonical
open R148ActualSecondMacroCompleteContactAtlas
open R148ActualOriginalPredecessorOrder

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- The actual complete right address of each original block word. -/
def actualTape (b : Blocks) : List Bool := (word b).map Prod.snd

def actualCutBoundary (b : Blocks) : BoundaryId :=
  dfaRun ((actualTape b).take 14)

def actualReturnBits (b : Blocks) : List Bool := (actualTape b).drop 14

/-- The actual no-1111 trailing phase, read from the complete word at time 14.
The continuation by zeros is outside that cut for every StopsAt15 word. -/
def actualCutPhase (b : Blocks) : Fin 4 :=
  phaseRun (wordDigits (word b)) 14

def actualWholeSafe (b : Blocks) : Prop :=
  R148EPActualPredicateBridge.wholeSafe (actualCutBoundary b) (actualReturnBits b)

def actualOldSeed (b : Blocks) : Prop :=
  R148EPActualPredicateBridge.oldSeed
    (actualCutBoundary b) (actualCutPhase b) (actualReturnBits b)

/-- The producer's safe/old/order predicate on an actual complete address.
The comparison uses the full `(length, complement)` order and the actual
ZERO descriptor centre, without a supplied sign or representative history. -/
def actualSecondPredecessor (b : Blocks) : Prop :=
  actualWholeSafe b ∧
    (actualOldSeed b ∨ actualPairWordLT (word b) (word secondMacroNew1))

instance (b : Blocks) : Decidable (actualWholeSafe b) := by
  unfold actualWholeSafe R148EPActualPredicateBridge.wholeSafe
  infer_instance

instance (b : Blocks) : Decidable (actualOldSeed b) := by
  unfold actualOldSeed R148EPActualPredicateBridge.oldSeed
    R148EPActualPredicateBridge.wholeSafe
  infer_instance

instance (b : Blocks) : Decidable (actualSecondPredecessor b) := by
  unfold actualSecondPredecessor actualPairWordLT
  infer_instance

/-- Splitting the real address at 14 and reading its true remainder gives
exactly the complete boundary-DFA read. -/
theorem actual_whole_safe_iff_complete_boundary (b : Blocks) :
    actualWholeSafe b ↔ dfaRun (actualTape b) = emptyBoundaryId := by
  unfold actualWholeSafe R148EPActualPredicateBridge.wholeSafe
    actualCutBoundary actualReturnBits R148EPActualPredicateBridge.boundaryAdvance
    dfaRun
  rw [← List.foldl_append, List.take_append_drop]

/-- The finite safety test is equivalent to the actual set-valued boundary
history of the full address being empty, using the already proven DFA bridge. -/
theorem actual_whole_safe_iff_empty_boundary_history (b : Blocks) :
    actualWholeSafe b ↔
      R148BoundaryObserver.leftRun (actualTape b) = (∅ : BoundaryBelief) := by
  rw [actual_whole_safe_iff_complete_boundary]
  constructor
  · exact dfaRun_empty_implies_leftRun_empty (actualTape b)
  · intro h
    apply (R148EPActualPredicateBridge.boundarySubset_empty_iff_actual _).mp
    rw [dfaRun_leftRun]
    exact h

/-- The actual phase at time 14 is independent of EVERY original continuation,
not just of the zero continuation used by the finite predicate. -/
theorem actual_cut_phase_eq_every_continuation
    (b : Blocks) (hb : StopsAt 15 b) (e : Digits) :
    actualCutPhase b = phaseRun (prefixRight (word b) e) 14 := by
  have hl := hb.length_lower
  have h13 := wordDigits_at_lt (word b) e (n := 13) (by omega)
  have h12 := wordDigits_at_lt (word b) e (n := 12) (by omega)
  have h11 := wordDigits_at_lt (word b) e (n := 11) (by omega)
  change
    (if wordDigits (word b) 13 then
      if wordDigits (word b) 12 then
        if wordDigits (word b) 11 then 3 else 2
      else 1
    else 0) =
    (if prefixRight (word b) e 13 then
      if prefixRight (word b) e 12 then
        if prefixRight (word b) e 11 then 3 else 2
      else 1
    else 0)
  rw [h13, h12, h11]

/-- This exact forty-word finite elimination is kernel reduction of the actual
full-word predicate, not a scan or an assumed original-predecessor table. -/
theorem actual_neighbour_predicate_filter_eq_twelve_old :
    secondNeighbourWords.filter actualSecondPredecessor = secondOldWords := by
  decide +kernel

theorem all_twelve_old_actual_predecessor
    (b : Blocks) (hb : b ∈ secondOldWords) : actualSecondPredecessor b := by
  have h := actual_neighbour_predicate_filter_eq_twelve_old.symm ▸ hb
  exact (Finset.mem_filter.mp h).2

/-- Every actual whole-cell contact from the complete predicate domain is an
old selected word. It quantifies over ALL StopsAt15 cells and all physical
points; neither candidate193 nor literal61 is a premise. -/
theorem actual_predecessor_whole_contact_implies_twelve_old
    (b : Blocks) (hb : StopsAt 15 b) (hpred : actualSecondPredecessor b)
    (hcontact : ∃ i : Fin 2,
      (planeCell (secondNewCell i) ∩ planeCell b).Nonempty) :
    b ∈ secondOldWords := by
  have h40 := second_actual_new_whole_contact_subset_table b hb hcontact
  rw [← actual_neighbour_predicate_filter_eq_twelve_old]
  exact Finset.mem_filter.mpr ⟨h40, hpred⟩

/-- The contrapositive excludes the ENTIRE intersection, including all tails
and all boundary aliases, for any other actual predicate member. -/
theorem actual_other_predecessor_whole_contact_empty
    (b : Blocks) (hb : StopsAt 15 b) (hpred : actualSecondPredecessor b)
    (hnot : b ∉ secondOldWords) (i : Fin 2) :
    planeCell (secondNewCell i) ∩ planeCell b = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hnot (actual_predecessor_whole_contact_implies_twelve_old b hb hpred
    ⟨i, x, hx⟩)

/-- The full actual stopping predicate domain, without endpoint restrictions. -/
def actualSecondPredecessorDomain : Set Blocks :=
  {b | StopsAt 15 b ∧ actualSecondPredecessor b}

def actualSecondPredecessorUnion : Set stablePlane :=
  ⋃ b ∈ actualSecondPredecessorDomain, planeCell b

def actualSecondPredecessorAttachment : Set stablePlane :=
  actualSecondPredecessorUnion ∩ secondNewSupport

/-- The WHOLE actual attachment is exactly the twelve-old attachment, even
though the global predicate domain is larger than the frozen 61-word domain. -/
theorem actual_full_predecessor_attachment_eq_twelve_old :
    actualSecondPredecessorAttachment = secondWhole12Attachment := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx.1
    have hn := hx.2
    rw [second_new_support_eq_two_whole_cells] at hn
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hn
    have ho : b ∈ secondOldWords :=
      actual_predecessor_whole_contact_implies_twelve_old b hb.1 hb.2
        ⟨i, x, hxi, hxb⟩
    exact ⟨Set.mem_iUnion₂.mpr ⟨b, ho, hxb⟩, hx.2⟩
  · intro hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx.1
    have hs : StopsAt 15 b := by
      obtain ⟨k, _, hkb⟩ := Finset.mem_image.mp hb
      rw [← hkb]
      exact second_cut_cells_stopsAt_fifteen (secondOldIndex k)
    exact ⟨Set.mem_iUnion₂.mpr
      ⟨b, ⟨hs, all_twelve_old_actual_predecessor b hb⟩, hxb⟩, hx.2⟩

/-- The previously classified literal attachment can now be consumed for the
full actual predicate attachment without claiming equality of the domains. -/
theorem actual_full_predecessor_attachment_eq_literal_sixty_one :
    actualSecondPredecessorAttachment = secondWhole61Attachment := by
  rw [actual_full_predecessor_attachment_eq_twelve_old,
    second_whole61attachment_eq_whole12attachment]

/-- All twenty-four already proven complete contacts form this actual full
predicate attachment. No finite sample is substituted for a whole carrier. -/
theorem actual_full_predecessor_attachment_eq_complete_contact_atlas :
    actualSecondPredecessorAttachment =
      ⋃ i : Fin 2, ⋃ k : Fin 12, secondCrossModel i k := by
  rw [actual_full_predecessor_attachment_eq_literal_sixty_one]
  exact second_whole61_attachment_eq_contact_atlas

end RauzyN4.R148ActualSecondMacroPredecessorFiltering

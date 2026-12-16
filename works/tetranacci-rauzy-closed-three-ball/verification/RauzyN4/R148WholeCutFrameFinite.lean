import RauzyN4.R148OrderedContextStep
import RauzyN4.R148EPActualPredicateBridge
import RauzyN4.R148ActualStoppingPairAdmissionBridge

/-!
WORKSPACE CANDIDATE: compilation is delegated to the root's exclusive n4 run.

Finite whole-cell cut frames computed from the ACTUAL GI row, the actual EP
whole-safe/source-seed predicates, actual order tags, native integer carries,
and the FQ47 model frames. No archived Boolean is an input to a definition or
theorem. A literal list occurs only as the right side of a closed equality.

This file proves finite row reductions. The all-history map into those rows,
the contact-to-FQ47 implication, helper ownership and scheduling are separate
semantic obligations. In particular, an arbitrary predecessor union is NOT
asserted to equal this contact-relevant finite subfamily.
-/

noncomputable section
open Set

namespace RauzyN4.R148WholeCutFrameFinite

open OriginalStopping R148CarryCoordinates R148EqualityTailData
open R148GIOrderedHistoryData R148OrderedContextStep
open R148ActualMacroPredecessorNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

abbrev GI := OrderedTriple
abbrev CutFrame := ℕ × Z4
abbrev EndpointCompletion := GI × Fin 4

/-- One entire affine copy of the original tile, with all infinite tails. -/
def frameCarrier (f : CutFrame) : Set stablePlane :=
  normalFormHomeomorph f.1 f.2 '' planeTranslate 0

def frameUnion (s : Finset CutFrame) : Set stablePlane :=
  {x | ∃ f ∈ s, x ∈ frameCarrier f}

def endpointCutFrame (t : GI) (n : ℕ) : CutFrame :=
  (n + 1, -toNative (carryAt t.equalityId) + wordShift (returnWord n))

def childCutFrame (c : ℕ) : CutFrame :=
  (c + 1, wordShift (returnWord c))

def shiftFrame (q : Z4) (f : CutFrame) : CutFrame := (f.1, q + f.2)

/-- The shorter cell's true integral affine normalization of the longer. -/
def orientedPairFrame (a b : CutFrame) : CutFrame :=
  if a.1 ≤ b.1 then
    (b.1 - a.1, (inverseIntegerM^[a.1]) (b.2 - a.2))
  else
    (a.1 - b.1, (inverseIntegerM^[b.1]) (a.2 - b.2))

def modelFrame (m : R148ActualStoppingPairAdmissionBridge.ModelId) : CutFrame :=
  (R148ActualStoppingPairAdmissionBridge.modelGap m,
    R148ActualStoppingPairAdmissionBridge.modelOffset m)

/-- FQ47 frame membership is recomputed from integers, never from tailHit. -/
def contactRelevant (a b : CutFrame) : Prop :=
  ∃ m : R148ActualStoppingPairAdmissionBridge.ModelId,
    orientedPairFrame a b = modelFrame m

instance contactRelevant_decidable (a b : CutFrame) :
    Decidable (contactRelevant a b) := by
  unfold contactRelevant
  infer_instance

def endpointBefore (t : GI) (leftCount rightCount : ℕ) : Prop :=
  rightCount < leftCount ∨
    (rightCount = leftCount ∧
      t.orderTag = R148OrderedHistorySemantics.orderGreater)

def endpointOrdinaryPredecessor (t : GI) (leftCount rightCount : ℕ) : Prop :=
  R148EPActualPredicateBridge.wholeSafe t.boundaryId
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail rightCount) ∧
    (R148EPActualPredicateBridge.oldSeed t.boundaryId
        (rightPhaseAt t.equalityId)
        (R148ActualSecondMacroStoppingCompletion.rightReturnTail rightCount) ∨
      endpointBefore t leftCount rightCount)

instance endpointOrdinaryPredecessor_decidable
    (t : GI) (c n : ℕ) : Decidable (endpointOrdinaryPredecessor t c n) := by
  unfold endpointOrdinaryPredecessor endpointBefore
    R148EPActualPredicateBridge.oldSeed R148EPActualPredicateBridge.wholeSafe
  infer_instance

def endpointSourceSeed (t : GI) (n : ℕ) : Prop :=
  R148EPActualPredicateBridge.wholeSafe t.boundaryId
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail n) ∧
    R148EPActualPredicateBridge.oldSeed t.boundaryId
      (rightPhaseAt t.equalityId)
      (R148ActualSecondMacroStoppingCompletion.rightReturnTail n)

instance endpointSourceSeed_decidable (t : GI) (n : ℕ) :
    Decidable (endpointSourceSeed t n) := by
  unfold endpointSourceSeed R148EPActualPredicateBridge.oldSeed
    R148EPActualPredicateBridge.wholeSafe
  infer_instance

/-- ALL legal first returns of ALL triples in the genuine fixed GI row. -/
def endpointCompletions (i : OrderedContextId) : Finset EndpointCompletion :=
  (orderedContextFinset i).biUnion (fun t =>
    ((Finset.univ : Finset (Fin 4)).filter
      (fun n => n.val + (rightPhaseAt t.equalityId).val < 4)).image
        (fun n => (t, n)))

def cutFrameFinset (i : OrderedContextId) (c : Fin 4) : Finset CutFrame :=
  ((endpointCompletions i).filter (fun e =>
    endpointOrdinaryPredecessor e.1 c.val e.2.val ∧
      contactRelevant (childCutFrame c.val) (endpointCutFrame e.1 e.2.val))).image
    (fun e => endpointCutFrame e.1 e.2.val)

def ordinaryFramesAt (i : OrderedContextId) (c : Fin 4)
    (newFrames : Finset CutFrame) : Finset CutFrame :=
  ((endpointCompletions i).filter (fun e =>
    endpointOrdinaryPredecessor e.1 c.val e.2.val ∧
      ∃ f ∈ newFrames, contactRelevant f (endpointCutFrame e.1 e.2.val))).image
    (fun e => endpointCutFrame e.1 e.2.val)

def sourceSeedFramesAt (i : OrderedContextId) (translation : Z4)
    (ownNew : CutFrame) : Finset CutFrame :=
  ((endpointCompletions i).filter (fun e =>
    endpointSourceSeed e.1 e.2.val ∧
      contactRelevant ownNew (shiftFrame translation
        (endpointCutFrame e.1 e.2.val)))).image
    (fun e => shiftFrame translation (endpointCutFrame e.1 e.2.val))

theorem mem_endpointCompletions (i : OrderedContextId)
    (t : GI) (n : Fin 4) :
    (t,n) ∈ endpointCompletions i ↔
      t ∈ orderedContextFinset i ∧
        n.val + (rightPhaseAt t.equalityId).val < 4 := by
  simp [endpointCompletions]

theorem mem_cutFrameFinset (i : OrderedContextId) (c : Fin 4)
    (f : CutFrame) :
    f ∈ cutFrameFinset i c ↔
      ∃ t ∈ orderedContextFinset i, ∃ n : Fin 4,
        n.val + (rightPhaseAt t.equalityId).val < 4 ∧
        endpointOrdinaryPredecessor t c.val n.val ∧
        contactRelevant (childCutFrame c.val) (endpointCutFrame t n.val) ∧
        endpointCutFrame t n.val = f := by
  constructor
  · intro hf
    obtain ⟨⟨t,n⟩, he, hframe⟩ := Finset.mem_image.mp hf
    obtain ⟨hrow, hpred, hcontact⟩ := Finset.mem_filter.mp he
    obtain ⟨ht, hn⟩ := (mem_endpointCompletions i t n).mp hrow
    exact ⟨t, ht, n, hn, hpred, hcontact, hframe⟩
  · rintro ⟨t, ht, n, hn, hpred, hcontact, hframe⟩
    apply Finset.mem_image.mpr
    exact ⟨(t,n), Finset.mem_filter.mpr
      ⟨(mem_endpointCompletions i t n).mpr ⟨ht, hn⟩, hpred, hcontact⟩,
      hframe⟩

def bad1NewFrames : Finset CutFrame := {childCutFrame 1, childCutFrame 2}
def bad1OldFrames : Finset CutFrame := ordinaryFramesAt 2355 1 bad1NewFrames

def bad1LiteralOldFrames : Finset CutFrame :=
  {(1, ![1,0,-1,1]), (1, ![1,0,0,-1]), (1, ![1,1,-1,-1]),
   (2, ![1,0,0,1]), (2, ![1,1,-1,0]), (2, ![1,1,-1,1]),
   (2, ![1,1,0,-1]), (3, ![2,1,0,1])}

/-- The helper uses the actual -toNative H translation in the trigger cut. -/
def bad2HelperShift : Z4 := -toNative ![0,1,0,0]
def bad2TriggerFrame : CutFrame := childCutFrame 0
def bad2HelperFrame : CutFrame := shiftFrame bad2HelperShift (childCutFrame 0)
def bad2NewFrames : Finset CutFrame := {bad2TriggerFrame, bad2HelperFrame}

def bad2OldFrames : Finset CutFrame :=
  sourceSeedFramesAt 2472 0 bad2TriggerFrame ∪
    sourceSeedFramesAt 2460 bad2HelperShift bad2HelperFrame

def bad2LiteralOldFrames : Finset CutFrame :=
  {(1, ![0,-2,2,0]), (1, ![0,-2,2,1]), (1, ![0,-1,1,1]),
   (1, ![0,-1,2,-1]), (1, ![0,0,0,1]), (1, ![0,0,1,-1]),
   (2, ![0,1,1,-1]), (2, ![1,-1,1,1]), (2, ![1,-1,2,-1]),
   (2, ![1,0,0,1]), (3, ![2,0,1,1]), (3, ![2,0,2,-1])}

/-- These cardinalities refer to the genuine GI endpoints and every legal
nonempty first-return tail before any safety or admission filtering. -/
theorem bad1_all_legal_count : (endpointCompletions 2355).card = 56 := by
  decide +kernel

theorem bad2_all_legal_counts :
    (endpointCompletions 2472).card = 54 ∧
      (endpointCompletions 2460).card = 60 := by
  decide +kernel

/-- Closed finite kernel reduction of genuine whole frames, including every
source-seed/order case in the row. -/
theorem bad1_old_frames_exact : bad1OldFrames = bad1LiteralOldFrames := by
  decide +kernel

theorem bad2_old_frames_exact : bad2OldFrames = bad2LiteralOldFrames := by
  decide +kernel

theorem bad1_old_whole_union_exact :
    frameUnion bad1OldFrames = frameUnion bad1LiteralOldFrames :=
  congrArg frameUnion bad1_old_frames_exact

theorem bad2_old_whole_union_exact :
    frameUnion bad2OldFrames = frameUnion bad2LiteralOldFrames :=
  congrArg frameUnion bad2_old_frames_exact

theorem bad_old_frame_counts :
    bad1OldFrames.card = 8 ∧ bad2OldFrames.card = 12 := by
  rw [bad1_old_frames_exact, bad2_old_frames_exact]
  decide +kernel

end RauzyN4.R148WholeCutFrameFinite

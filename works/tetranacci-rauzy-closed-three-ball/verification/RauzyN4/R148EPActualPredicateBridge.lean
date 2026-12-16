import RauzyN4.R148BoundarySubsetSemantics
import RauzyN4.R148AllHistoryContextSemantics
import RauzyN4.R148ContextTableStep
import RauzyN4.R148RelativeBeliefPortals
import RauzyN4.R148CompleteStoppingClock

/-!
  A small actual semantic bridge for the frozen original-predecessor rows.

  This file deliberately stops before the cut-1 endpoint/order theorem.  The
  predicates below are the literal finite-DFA and order formulas used by the
  frozen producer.  The imported finite 236-row theorem identifies the empty
  boundary subset with the unique id `emptyBoundaryId`, so a whole-safe DFA
  read is equivalent to an empty all-history boundary belief.  The endpoint
  theorem below keeps the actual `PairWord` witness explicit.  No JSON row,
  card computation, HIT statement, or representative history is used here.
-/

noncomputable section
open Set

namespace RauzyN4.R148EPActualPredicateBridge

open RauzyN4.R148BoundarySubsetData
open RauzyN4.R148BoundarySubsetSemantics
open RauzyN4.R148AllHistoryContextSemantics
open RauzyN4.R148EqualityTailData
open RauzyN4.R148EqualityTailRealization
open RauzyN4.R148CompleteStoppingClock
open RauzyN4.R148ContextTableStep
open OriginalStopping

set_option autoImplicit false

/-! `boundaryAdvance` is the source's `O.advance` with an arbitrary actual
    endpoint id.  It reads exactly the right-return tail. -/
def boundaryAdvance (q : BoundaryId) (tail : List Bool) : BoundaryId :=
  tail.foldl (fun q a => boundaryTransition q a) q

/-! The source loop is `count < 4-right_run`, with tail `1^count 0`. -/
def legalReturnTail (rightRun : Fin 4) (tail : List Bool) : Prop :=
  ∃ count : ℕ,
    tail = List.replicate count true ++ [false] ∧
      count + rightRun.val < 4

def wholeSafe (q : BoundaryId) (tail : List Bool) : Prop :=
  boundaryAdvance q tail = emptyBoundaryId

def oldSeed (q : BoundaryId) (rightRun : Fin 4) (tail : List Bool) : Prop :=
  if rightRun.val = 0 then q = emptyBoundaryId else wholeSafe q tail

/-! `sign = 1` is the source's right-versus-root equal-length tie case. -/
def earlier (leftReturnLength : ℕ) (tail : List Bool) (sign : Int) : Prop :=
  tail.length < leftReturnLength ∨
    (tail.length = leftReturnLength ∧ sign = 1)

def originalPredecessor (q : BoundaryId) (rightRun : Fin 4)
    (leftReturnLength : ℕ) (sign : Int) (tail : List Bool) : Prop :=
  wholeSafe q tail ∧
    (oldSeed q rightRun tail ∨ earlier leftReturnLength tail sign)

/-! This is the actual all-history endpoint predicate.  Its value is exactly
    a context membership, so it retains every paired history in
    `mem_actualContext_iff`. -/
def actualEndpoint (left : List Bool) (j : Fin 128) (q : BoundaryId) : Prop :=
  (j, boundarySubset q) ∈ actualContext left

theorem actualEndpoint_iff
    (left : List Bool) (j : Fin 128) (q : BoundaryId) :
    actualEndpoint left j q ↔
      ∃ w : PairWord, w.map Prod.fst = left ∧
        Trace zeroStateId w j ∧
          R148BoundaryObserver.leftRun (w.map Prod.snd) =
            boundarySubset q := by
  exact mem_actualContext_iff left j (boundarySubset q)

/-! Exact set-valued replay of the arbitrary-id DFA. -/
theorem boundaryAdvance_subset (q : BoundaryId) (tail : List Bool) :
    boundarySubset (boundaryAdvance q tail) =
      boundaryRead (boundarySubset q) tail := by
  simpa [boundaryAdvance, boundaryRead] using
    (fold_boundary_subset_eq q (boundarySubset q) rfl tail)

/-! The forward direction of the DFA/belief bridge.  The reverse direction is
    added below from the literal finite empty-row uniqueness theorem. -/
theorem wholeSafe_implies_empty_belief
    {q : BoundaryId} {tail : List Bool} (h : wholeSafe q tail) :
    boundaryRead (boundarySubset q) tail =
      (∅ : BoundaryBelief) := by
  calc
    boundaryRead (boundarySubset q) tail =
        boundarySubset (boundaryAdvance q tail) :=
      (boundaryAdvance_subset q tail).symm
    _ = boundarySubset emptyBoundaryId := by rw [h]
    _ = (∅ : BoundaryBelief) := empty_subset_eq_empty

/-! The finite uniqueness check is the existing literal 236-row kernel
    computation.  This local alias exposes it next to the actual predicate
    bridge without replacing it by a cardinality or list-membership premise. -/
theorem boundarySubset_empty_iff_actual (q : BoundaryId) :
    boundarySubset q = (∅ : Finset BoundaryState) ↔
      q = emptyBoundaryId := by
  exact RauzyN4.R148RelativeBeliefPortals.boundarySubset_empty_iff q

/-! The converse uses exactly the finite empty-row uniqueness above. -/
theorem wholeSafe_iff_empty_belief
    {q : BoundaryId} {tail : List Bool} :
    wholeSafe q tail ↔
      boundaryRead (boundarySubset q) tail = (∅ : BoundaryBelief) := by
  constructor
  · exact wholeSafe_implies_empty_belief
  · intro h
    have hsubset :
        boundarySubset (boundaryAdvance q tail) =
          (∅ : Finset BoundaryState) := by
      rw [boundaryAdvance_subset q tail]
      exact h
    exact (boundarySubset_empty_iff_actual _).mp hsubset

/-! Actual endpoint witnesses all carry the same boundary belief.  Thus the
    DFA tail safety can be stated without choosing a representative history:
    `wholeSafe` is equivalent to every all-history witness at that endpoint
    reading the tail to the empty belief. -/
theorem actualEndpoint_tail_safe_iff
    (left : List Bool) (j : Fin 128) (q : BoundaryId)
    (hend : actualEndpoint left j q) (tail : List Bool) :
    wholeSafe q tail ↔
      ∀ w : PairWord,
        (w.map Prod.fst = left ∧ Trace zeroStateId w j ∧
          R148BoundaryObserver.leftRun (w.map Prod.snd) =
            boundarySubset q) →
          boundaryRead (R148BoundaryObserver.leftRun (w.map Prod.snd)) tail =
            (∅ : BoundaryBelief) := by
  constructor
  · intro hsafe w hw
    rw [hw.2.2]
    exact wholeSafe_implies_empty_belief hsafe
  · intro hall
    obtain ⟨w, hleft, htrace, hbelief⟩ :=
      (actualEndpoint_iff left j q).mp hend
    have hempty :
        boundaryRead (R148BoundaryObserver.leftRun (w.map Prod.snd)) tail =
          (∅ : BoundaryBelief) := by
      exact hall w ⟨hleft, htrace, hbelief⟩
    apply wholeSafe_iff_empty_belief.mpr
    rw [← hbelief]
    exact hempty

end RauzyN4.R148EPActualPredicateBridge

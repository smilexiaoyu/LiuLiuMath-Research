import RauzyN4.R148RelativeHistoryPortals

/-!
  Convert an actual relative-history belief certificate into the full-DFA
  emptiness required by the geometric portal consumer.

  The finite subset table has one and only one empty row.  This file keeps
  that finite fact explicit: an empty read from the actual history belief is
  first transported to the complete left word, then identified with the
  distinguished `emptyBoundaryId`, and only then passed to the portal
  theorem.  No shortest representative or unconditional Good-state claim
  is introduced.
-/
noncomputable section
open Set
namespace RauzyN4.R148RelativeBeliefPortals
open RauzyN4.R148RelativeHistoryPortals
open RauzyN4.R148AllHistoryContextSemantics
open RauzyN4.R148BoundaryPortalSemantics
open RauzyN4.R148BoundarySubsetData
open RauzyN4.R148BoundarySubsetSemantics
open RauzyN4.R148BoundaryObserver
open RauzyN4.R148EqualityTailRealization
open RauzyN4.R148EqualityTailData
open RauzyN4.OriginalStopping
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

/-! The generated 236-row table contains exactly one empty subset, namely
the row selected by `emptyBoundaryId`.  This is a kernel computation over
the literal frozen table, rather than a cardinality or path assertion. -/
theorem boundarySubset_empty_iff (q : BoundaryId) :
    boundarySubset q = (∅ : Finset BoundaryState) ↔
      q = emptyBoundaryId := by
  fin_cases q <;> decide +kernel

/-! The state-set empty read is equivalent to the distinguished DFA state
for the complete finite left word. -/
theorem boundaryRead_history_empty_implies_dfaRun_empty
    (p suffix : PairWord)
    (hbelief :
      boundaryRead (leftRun (p.map Prod.snd)) (suffix.map Prod.fst) =
        (∅ : BoundaryBelief)) :
    dfaRun (fullLeftBits p suffix) = emptyBoundaryId := by
  have hread :
      boundaryRead rootSubset (fullLeftBits p suffix) =
        (∅ : BoundaryBelief) := by
    rw [boundaryRead_history_append]
    exact hbelief
  have hleft :
      leftRun (fullLeftBits p suffix) =
        (∅ : BoundaryBelief) := by
    simpa [boundaryRead, leftRun] using hread
  have hsubset :
      boundarySubset (dfaRun (fullLeftBits p suffix)) =
        (∅ : Finset BoundaryState) := by
    rw [dfaRun_leftRun]
    exact hleft
  exact (boundarySubset_empty_iff (dfaRun (fullLeftBits p suffix))).mp hsubset

/-! Main consumer: arbitrary actual histories and a relative suffix remain
fully quantified.  The only extra input over the relative portal theorem is
that the suffix, read from the actual left-history belief, reaches the empty
finite subset state. -/
theorem relative_history_trace_realInteriorPortal_of_empty_belief
    {ip iq ir j : Fin 128} {p q suffix : PairWord}
    (hp : Trace zeroStateId p ip) (hq : Trace zeroStateId q iq)
    (hleft : p.map Prod.fst = q.map Prod.fst)
    (hsuffix : Trace ir suffix j)
    (hcarry : carryAt ir = carryAt iq-carryAt ip)
    (hphaseL : leftPhaseAt ir = rightPhaseAt ip)
    (hphaseR : rightPhaseAt ir = rightPhaseAt iq)
    (a b : Blocks) (leftCompletion rightCompletion : PairWord)
    (ha : leftHistoryWord p suffix = word a ++ leftCompletion)
    (hb : rightHistoryWord q suffix = word b ++ rightCompletion)
    (hbelief :
      boundaryRead (leftRun (p.map Prod.snd)) (suffix.map Prod.fst) =
        (∅ : BoundaryBelief)) :
    realInteriorPortal a b := by
  have hempty : dfaRun (fullLeftBits p suffix) = emptyBoundaryId :=
    boundaryRead_history_empty_implies_dfaRun_empty p suffix hbelief
  exact relative_history_trace_realInteriorPortal_of_dfa_empty
    hp hq hleft hsuffix hcarry hphaseL hphaseR
    a b leftCompletion rightCompletion ha hb hempty

end RauzyN4.R148RelativeBeliefPortals

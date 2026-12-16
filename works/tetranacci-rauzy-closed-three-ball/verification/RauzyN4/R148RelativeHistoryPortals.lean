import RauzyN4.R148AllHistoryContextSemantics
import RauzyN4.R148BoundaryPortalSemantics

/-!
  A history-parametric consumer of the R148 relative equality trace.

  The finite suffix is allowed to start after two arbitrary actual histories
  with the same left tape.  The two complete stopping decompositions below
  are hypotheses about those full history words; no representative route is
  selected.  The DFA hypothesis is likewise made on the whole left word
  `p.map Prod.snd ++ suffix.map Prod.fst`, so it can be supplied by a finite
  word certificate without silently replacing the history by a shortest row.
-/
noncomputable section
open Set
namespace RauzyN4.R148RelativeHistoryPortals
open RauzyN4.R148AllHistoryContextSemantics
open RauzyN4.R148BoundaryPortalSemantics
open RauzyN4.R148BoundarySubsetData
open RauzyN4.R148BoundarySubsetSemantics
open RauzyN4.R148BoundaryObserver
open RauzyN4.OriginalStopping
open RauzyN4.OriginalContextCandidateGeometry
open RauzyN4.R148TraceInteriorPortals
open RauzyN4.R148EqualityTailRealization
open RauzyN4.R148EqualityTailData
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

/-! The pair words whose right tapes are the two complete stopped addresses.
The left address has the right tape of `p`, followed by the left tape of the
relative suffix.  The right address has the right tapes of `q` and `suffix`.
-/
def leftHistoryWord (p suffix : PairWord) : PairWord :=
  rightWord p ++ leftWord suffix

def rightHistoryWord (q suffix : PairWord) : PairWord :=
  rightWord q ++ rightWord suffix

def fullLeftBits (p suffix : PairWord) : List Bool :=
  p.map Prod.snd ++ suffix.map Prod.fst

theorem prefixRight_leftHistoryWord (p suffix : PairWord) (d : Digits) :
    prefixRight (leftHistoryWord p suffix) d =
      prefixRight p (prefixLeft suffix d) := by
  simp only [leftHistoryWord, prefixRight_append,
    prefixRight_rightWord, prefixRight_leftWord]

theorem prefixRight_rightHistoryWord (q suffix : PairWord) (d : Digits) :
    prefixRight (rightHistoryWord q suffix) d =
      prefixRight q (prefixRight suffix d) := by
  simp only [rightHistoryWord, prefixRight_append,
    prefixRight_rightWord]

theorem leftHistoryWord_leftBits (p suffix : PairWord) :
    (leftHistoryWord p suffix).map Prod.fst = fullLeftBits p suffix := by
  simp [leftHistoryWord, fullLeftBits, leftWord, rightWord, Function.comp_def]

/-! Prefix/fold identities expose the exact finite word consumed by the
boundary DFA.  These are independent of any route table. -/
theorem prefixRight_foldr (u : PairWord) (d : Digits) :
    prefixRight u d = (u.map Prod.snd).foldr cons d := by
  induction u with
  | nil => rfl
  | cons a u ih =>
      change cons a.2 (prefixRight u d) =
        cons a.2 ((u.map Prod.snd).foldr cons d)
      rw [ih]

theorem prefixLeft_foldr (u : PairWord) (d : Digits) :
    prefixLeft u d = (u.map Prod.fst).foldr cons d := by
  induction u with
  | nil => rfl
  | cons a u ih =>
      change cons a.1 (prefixLeft u d) =
        cons a.1 ((u.map Prod.fst).foldr cons d)
      rw [ih]

theorem prefixRight_prefixLeft_foldr
    (p suffix : PairWord) (d : Digits) :
    prefixRight p (prefixLeft suffix d) =
      (fullLeftBits p suffix).foldr cons d := by
  rw [prefixRight_foldr, prefixLeft_foldr]
  simp only [fullLeftBits, List.foldr_append]

/-! `runFromAt` is already the arbitrary-initial-state version used by the
boundary consumer.  The following list theorem lets us consume a complete
history word in one finite fold, rather than only a bare `prefixLeft`. -/
theorem runFromAt_foldr
    (q : BoundaryId) (u : List Bool) (d : Digits) :
    runFromAt q (u.foldr cons d) u.length =
      u.foldl (fun q a => boundaryTransition q a) q := by
  induction u generalizing q d with
  | nil => rfl
  | cons a u ih =>
      change runFromAt q (cons a (u.foldr cons d)) (u.length + 1) =
        u.foldl (fun q a => boundaryTransition q a)
          (boundaryTransition q a)
      rw [runFromAt_cons]
      exact ih (q := boundaryTransition q a) (d := d)

theorem dfaRunAt_foldr (u : List Bool) (d : Digits) :
    dfaRunAt (u.foldr cons d) u.length = dfaRun u := by
  rw [dfaRunAt_eq_runFromAt]
  simpa [dfaRun] using runFromAt_foldr initialBoundaryId u d

theorem dfaRunAt_historyLeft (p suffix : PairWord) (d : Digits) :
    dfaRunAt (prefixRight p (prefixLeft suffix d))
        (p.length + suffix.length) =
      dfaRun (fullLeftBits p suffix) := by
  have hword := prefixRight_prefixLeft_foldr p suffix d
  have hlen : (fullLeftBits p suffix).length = p.length + suffix.length := by
    simp [fullLeftBits]
  rw [hword, ← hlen]
  exact dfaRunAt_foldr (fullLeftBits p suffix) d

/-! The main bridge.  The stopping hypotheses are on the two actual full
history words.  The relative trace supplies the two legal addresses and
their exact code equality; the finite whole-word empty DFA run supplies
interior membership of their common point. -/
theorem relative_history_trace_realInteriorPortal_of_dfa_empty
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
    (hempty : dfaRun (fullLeftBits p suffix) = emptyBoundaryId) :
    realInteriorPortal a b := by
  obtain ⟨hleftLegal, hrightLegal, hcode⟩ :=
    relative_trace_all_history_addresses hp hq hleft hsuffix hcarry
      hphaseL hphaseR
  let dL : Digits := tailDigitL j
  let dR : Digits := tailDigitR j
  have hleftLegal' :
      Admissible (prefixRight p (prefixLeft suffix dL)) := by
    simpa [dL] using hleftLegal
  have hrightLegal' :
      Admissible (prefixRight q (prefixRight suffix dR)) := by
    simpa [dR] using hrightLegal
  have hcode' :
      originalCode (prefixRight q (prefixRight suffix dR)) =
        originalCode (prefixRight p (prefixLeft suffix dL)) := by
    simpa [dL, dR] using hcode
  have hleftPrefix :
      prefixRight (word a) (prefixRight leftCompletion dL) =
        prefixRight p (prefixLeft suffix dL) := by
    calc
      prefixRight (word a) (prefixRight leftCompletion dL) =
          prefixRight (word a ++ leftCompletion) dL :=
        (prefixRight_append (word a) leftCompletion dL).symm
      _ = prefixRight (leftHistoryWord p suffix) dL := by rw [← ha]
      _ = prefixRight p (prefixLeft suffix dL) :=
        prefixRight_leftHistoryWord p suffix dL
  have hrightPrefix :
      prefixRight (word b) (prefixRight rightCompletion dR) =
        prefixRight q (prefixRight suffix dR) := by
    calc
      prefixRight (word b) (prefixRight rightCompletion dR) =
          prefixRight (word b ++ rightCompletion) dR :=
        (prefixRight_append (word b) rightCompletion dR).symm
      _ = prefixRight (rightHistoryWord q suffix) dR := by rw [← hb]
      _ = prefixRight q (prefixRight suffix dR) :=
        prefixRight_rightHistoryWord q suffix dR
  let x : stablePlane :=
    planeCode (prefixRight p (prefixLeft suffix dL))
  have hxa : x ∈ planeCell a := by
    change (x : R4) ∈ cylinder a
    refine ⟨prefixRight leftCompletion dL, ?_, ?_⟩
    · simpa [hleftPrefix] using hleftLegal'
    · simpa [x, planeCode, hleftPrefix]
  have hxb : x ∈ planeCell b := by
    change (x : R4) ∈ cylinder b
    refine ⟨prefixRight rightCompletion dR, ?_, ?_⟩
    · simpa [hrightPrefix] using hrightLegal'
    · simpa [x, planeCode, hrightPrefix] using hcode'
  have hrun :
      dfaRunAt (prefixRight p (prefixLeft suffix dL))
          (p.length + suffix.length) = emptyBoundaryId := by
    rw [dfaRunAt_historyLeft]
    exact hempty
  have hxi : x ∈ interior (planeTranslate 0) := by
    simpa [x] using
      (actual_dfaRunAt_empty_planeCode_interior hleftLegal' hrun)
  exact ⟨x, ⟨⟨hxa, hxb⟩, hxi⟩⟩

/-! A finite state-set formulation of the same whole-word read.  In
particular, the suffix is read from the actual history belief
`leftRun (p.map Prod.snd)`, not from the root or from a representative row.
-/
theorem boundaryRead_append (B : BoundaryBelief) (u v : List Bool) :
    boundaryRead B (u ++ v) = boundaryRead (boundaryRead B u) v := by
  simp [boundaryRead, List.foldl_append]

theorem boundaryRead_history_append (p suffix : PairWord) :
    boundaryRead rootSubset (fullLeftBits p suffix) =
      boundaryRead (leftRun (p.map Prod.snd)) (suffix.map Prod.fst) := by
  rw [fullLeftBits, boundaryRead_append]
  rfl

theorem boundaryRead_history_terminal_empty
    (p suffix : PairWord)
    (hempty : dfaRun (fullLeftBits p suffix) = emptyBoundaryId) :
    boundaryRead (leftRun (p.map Prod.snd)) (suffix.map Prod.fst) =
      (∅ : BoundaryBelief) := by
  have hleft : leftRun (fullLeftBits p suffix) = (∅ : BoundaryBelief) := by
    have hEq := dfaRun_leftRun (fullLeftBits p suffix)
    rw [hempty, empty_subset_eq_empty] at hEq
    exact hEq.symm
  calc
    boundaryRead (leftRun (p.map Prod.snd)) (suffix.map Prod.fst) =
        boundaryRead rootSubset (fullLeftBits p suffix) :=
      (boundaryRead_history_append p suffix).symm
    _ = leftRun (fullLeftBits p suffix) := rfl
    _ = ∅ := hleft

end RauzyN4.R148RelativeHistoryPortals

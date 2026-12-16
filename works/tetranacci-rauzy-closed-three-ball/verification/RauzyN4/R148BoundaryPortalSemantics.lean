import RauzyN4.R148BoundarySubsetSemantics
import RauzyN4.R148BoundaryContinuation
import RauzyN4.R148TraceInteriorPortals

/-!
  Semantic consumer for the frozen 236-state left-subset DFA.

  The actual-boundary continuation theorem is used only as a soundness
  implication: a legal address of an actual boundary point can never reach
  the empty DFA state.  Consequently an admissible address which does reach
  that state codes an original-interior point.  A finite paired Trace then
  supplies the common point of two complete stopping cells; its left DFA
  emptiness supplies interior membership directly, without identifying the
  236-state DFA with the older pair `observe` implementation.
-/
noncomputable section
open Set
namespace RauzyN4.R148BoundaryPortalSemantics
open RauzyN4.R148BoundarySubsetData
open RauzyN4.R148BoundarySubsetSemantics
open RauzyN4.R148BoundaryContinuation
open RauzyN4.R148BoundaryObserver
open RauzyN4.R148TraceInteriorPortals
open RauzyN4.R148EqualityTailRealization
open RauzyN4.R148EqualityTailData
open RauzyN4.OriginalStopping
open RauzyN4.OriginalContextCandidateGeometry
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

/-! Part I: arbitrary-initial-state finite runs. -/

def runFromAt (q : BoundaryId) (d : Digits) : ℕ → BoundaryId
  | 0 => q
  | n + 1 => boundaryTransition (runFromAt q d n) (d n)

theorem runFromAt_cons (q : BoundaryId) (a : Bool) (d : Digits) (n : ℕ) :
    runFromAt q (cons a d) (n + 1) =
      runFromAt (boundaryTransition q a) d n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      change boundaryTransition
          (runFromAt q (cons a d) (n + 1)) (d n) =
        boundaryTransition
          (runFromAt (boundaryTransition q a) d n) (d n)
      rw [ih]

theorem runFromAt_prefixLeft (q : BoundaryId) (w : PairWord) (d : Digits) :
    runFromAt q (prefixLeft w d) w.length =
      (w.map Prod.fst).foldl
        (fun q a => boundaryTransition q a) q := by
  induction w generalizing q d with
  | nil => rfl
  | cons a w ih =>
      change runFromAt q (cons a.1 (prefixLeft w d)) (w.length + 1) =
        (w.map Prod.fst).foldl
          (fun q a => boundaryTransition q a)
          (boundaryTransition q a.1)
      rw [runFromAt_cons]
      exact ih (q := boundaryTransition q a.1) (d := d)

theorem dfaRunAt_eq_runFromAt (d : Digits) (n : ℕ) :
    dfaRunAt d n = runFromAt initialBoundaryId d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change boundaryTransition (dfaRunAt d n) (d n) =
        boundaryTransition (runFromAt initialBoundaryId d n) (d n)
      rw [ih]

/- The finite DFA read of a left prefix is exactly the fold over its left
   pair digits.  This is a word-level identity, independent of any route
   table or chosen right completion. -/
theorem dfaRunAt_prefixLeft (w : PairWord) (d : Digits) :
    dfaRunAt (prefixLeft w d) w.length =
      dfaRun (w.map Prod.fst) := by
  rw [dfaRunAt_eq_runFromAt]
  simpa [dfaRun] using runFromAt_prefixLeft initialBoundaryId w d

/-! Part II: soundness at actual boundary points and its interior contrapositive. -/

theorem actual_boundary_dfaRunAt_ne_empty
    (hcont : BoundaryOuterContinuation)
    {x : stablePlane} (hx : x ∈ frontier (planeTranslate 0))
    {d : Digits} (hd : Admissible d)
    (hxd : originalCode d = (x : R4)) (n : ℕ) :
    dfaRunAt d n ≠ emptyBoundaryId := by
  intro h
  exact empty_leftRunAt_excludes_boundary hcont hx hd hxd
    (dfaRunAt_empty_implies_leftRunAt_empty d n h)

theorem actual_boundary_dfaRunAt_ne_empty_actual
    {x : stablePlane} (hx : x ∈ frontier (planeTranslate 0))
    {d : Digits} (hd : Admissible d)
    (hxd : originalCode d = (x : R4)) (n : ℕ) :
    dfaRunAt d n ≠ emptyBoundaryId :=
  actual_boundary_dfaRunAt_ne_empty actual_boundary_outer_continuation
    hx hd hxd n

theorem dfaRunAt_empty_planeCode_interior
    (hcont : BoundaryOuterContinuation)
    {d : Digits} (hd : Admissible d) {n : ℕ}
    (hempty : dfaRunAt d n = emptyBoundaryId) :
    planeCode d ∈ interior (planeTranslate 0) := by
  classical
  have htile : originalCode d ∈ originalTile := ⟨d, hd, rfl⟩
  have hT : planeCode d ∈ planeTranslate 0 := by
    change originalCode d ∈ translatedTile 0
    simpa [translatedTile_zero] using htile
  by_contra hnot
  have hfront : planeCode d ∈ frontier (planeTranslate 0) := by
    rw [frontier, (planeTranslate_isClosed 0).closure_eq]
    exact ⟨hT, hnot⟩
  exact (actual_boundary_dfaRunAt_ne_empty hcont hfront hd rfl n) hempty

theorem actual_dfaRunAt_empty_planeCode_interior
    {d : Digits} (hd : Admissible d) {n : ℕ}
    (hempty : dfaRunAt d n = emptyBoundaryId) :
    planeCode d ∈ interior (planeTranslate 0) :=
  dfaRunAt_empty_planeCode_interior actual_boundary_outer_continuation
    hd hempty

/-! Part III: an arbitrary finite paired equality trace consumes DFA emptiness
   as an actual interior witness for its two complete cells. -/

theorem trace_realInteriorPortal_of_dfa_empty
    {w : PairWord} {j : Fin 128}
    (ht : Trace zeroStateId w j)
    (a b : Blocks) (p q : PairWord)
    (ha : leftWord w = word a ++ p)
    (hb : rightWord w = word b ++ q)
    (hempty : dfaRun (w.map Prod.fst) = emptyBoundaryId) :
    realInteriorPortal a b := by
  have hreal := zero_initial_trace_realizes_same_point ht
  let dL : Digits := tailDigitL j
  let dR : Digits := tailDigitR j
  have hleftLegal : Admissible (prefixLeft w dL) := by
    simpa [dL] using hreal.1
  have hrightLegal : Admissible (prefixRight w dR) := by
    simpa [dR] using hreal.2.1
  have hcode :
      originalCode (prefixRight w dR) = originalCode (prefixLeft w dL) := by
    simpa [dL, dR] using hreal.2.2
  have hleftPrefix :
      prefixRight (word a) (prefixRight p dL) = prefixLeft w dL := by
    calc
      prefixRight (word a) (prefixRight p dL) =
          prefixRight (word a ++ p) dL :=
        (prefixRight_append (word a) p dL).symm
      _ = prefixRight (leftWord w) dL := by rw [← ha]
      _ = prefixLeft w dL := prefixRight_leftWord w dL
  have hrightPrefix :
      prefixRight (word b) (prefixRight q dR) = prefixRight w dR := by
    calc
      prefixRight (word b) (prefixRight q dR) =
          prefixRight (word b ++ q) dR :=
        (prefixRight_append (word b) q dR).symm
      _ = prefixRight (rightWord w) dR := by rw [← hb]
      _ = prefixRight w dR := prefixRight_rightWord w dR
  let x : stablePlane := planeCode (prefixLeft w dL)
  have hxa : x ∈ planeCell a := by
    change (x : R4) ∈ cylinder a
    refine ⟨prefixRight p dL, ?_, ?_⟩
    · simpa [hleftPrefix] using hleftLegal
    · simpa [x, planeCode, hleftPrefix]
  have hxb : x ∈ planeCell b := by
    change (x : R4) ∈ cylinder b
    refine ⟨prefixRight q dR, ?_, ?_⟩
    · simpa [hrightPrefix] using hrightLegal
    · simpa [x, planeCode, hrightPrefix] using hcode
  have hrun :
      dfaRunAt (prefixLeft w dL) w.length = emptyBoundaryId := by
    rw [dfaRunAt_prefixLeft]
    exact hempty
  have hxi : x ∈ interior (planeTranslate 0) := by
    simpa [x] using
      (actual_dfaRunAt_empty_planeCode_interior hleftLegal hrun)
  exact ⟨x, ⟨⟨hxa,hxb⟩,hxi⟩⟩

end RauzyN4.R148BoundaryPortalSemantics

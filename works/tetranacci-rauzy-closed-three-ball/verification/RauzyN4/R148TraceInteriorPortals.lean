import RauzyN4.R148FirstInteriorPortal
import RauzyN4.OriginalContextCandidateGeometry
import RauzyN4.OriginalStoppingPortalMerging

/-!
  Generic, conditional Trace-to-portal bridge for the R148 equality machine.

  A trace supplies two genuinely admissible infinite addresses with equal
  original code.  The hypotheses `ha` and `hb` say exactly that their left
  and right complete stopping prefixes have the displayed block/completion
  decompositions.  An empty observer on the diagonal left word then places
  the common coded point in the original interior.  No graph connectivity,
  universal empty-observer claim, or unconditional H0/H1 conclusion is made.
-/
noncomputable section
open Set
namespace RauzyN4.R148TraceInteriorPortals
open RauzyN4.OriginalStopping
open RauzyN4.OriginalContextCandidateGeometry
open RauzyN4.R148EqualityTailRealization
open RauzyN4.R148EqualityTailData
open RauzyN4.R148FirstInteriorPortal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The diagonalized left tape has exactly the left digits of the pair word. -/
theorem prefixRight_leftWord (w : PairWord) (d : Digits) :
    prefixRight (leftWord w) d = prefixLeft w d := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change cons a.1 (prefixRight (leftWord w) d) =
      cons a.1 (prefixLeft w d)
    rw [ih]

/-- Every member of `leftWord w` is diagonal. -/
theorem leftWord_diagonal (w : PairWord) :
    DiagonalWord (leftWord w) := by
  intro a ha
  simp only [leftWord] at ha
  rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
  rfl

theorem trace_realInteriorPortal
    {w : PairWord} {j : Fin 128}
    (ht : Trace zeroStateId w j)
    (a b : Blocks) (p q : PairWord)
    (ha : leftWord w = word a ++ p)
    (hb : rightWord w = word b ++ q)
    (hO : observe 0 eighteenShifts (leftWord w) = ∅) :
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
  have htile : originalCode (prefixLeft w dL) ∈ originalTile :=
    ⟨prefixLeft w dL, hleftLegal, rfl⟩
  let x : stablePlane :=
    ⟨originalCode (prefixLeft w dL), originalTile_subset_plane htile⟩
  have hxa : x ∈ planeCell a := by
    change (x : R4) ∈ cylinder a
    refine ⟨prefixRight p dL, ?_, ?_⟩
    · simpa [hleftPrefix] using hleftLegal
    · simpa [x, hleftPrefix]
  have hxb : x ∈ planeCell b := by
    change (x : R4) ∈ cylinder b
    refine ⟨prefixRight q dR, ?_, ?_⟩
    · simpa [hrightPrefix] using hrightLegal
    · simpa [x, hrightPrefix] using hcode
  have hz :
      (⟨originalCode (prefixRight (leftWord w) dL),
        originalCode_mem_plane _⟩ : stablePlane)
        ∈ interior (planeTranslate 0) :=
    empty_diagonal_tail_interior (leftWord w) (leftWord_diagonal w) hO dL
      (tail_left_admissible j)
  have hxz : x =
      (⟨originalCode (prefixRight (leftWord w) dL),
        originalCode_mem_plane _⟩ : stablePlane) := by
    apply Subtype.ext
    simpa [x] using (congrArg originalCode (prefixRight_leftWord w dL)).symm
  have hxi : x ∈ interior (planeTranslate 0) := by
    rw [hxz]
    exact hz
  exact ⟨x, ⟨⟨hxa,hxb⟩,hxi⟩⟩

end RauzyN4.R148TraceInteriorPortals

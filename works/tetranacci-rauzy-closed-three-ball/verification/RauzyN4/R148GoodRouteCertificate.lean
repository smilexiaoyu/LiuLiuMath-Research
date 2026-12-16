import RauzyN4.R148BoundarySubsetSemantics
import RauzyN4.R148EqualityTailRealization

/-! Generic finite Good-distance route certificate for the R148 product.

The product state is (equality Fin 128, boundary Fin 236).  A product
edge uses the actual `R148EqualityTailRealization.Edge` and advances
the 236-state boundary DFA with the left digit.  The generic theorem
below consumes a lookup certificate; it does not trust JSON, hashes,
`native_decide`, or an unproved Good census.

full_product.jsonl SHA256 (diagnostic source): 8af35b0cc002f74722663a4c3bd9d862ffa66d435a0bb19d2964aa23ff7166d7
The 32 literal rows at the end are the first Good batch only.
Their kernel checks are independent of the full 20,249-row table.
-/
noncomputable section
open Set
namespace RauzyN4.R148GoodRouteCertificate
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

open RauzyN4.R148BoundarySubsetData
open RauzyN4.R148BoundarySubsetSemantics
open RauzyN4.R148EqualityTailRealization

@[ext] structure ProductState where
  eqState : Fin 128
  boundaryId : BoundaryId
deriving DecidableEq

def productNode (p : ProductState) : ℕ :=
  p.eqState.val * 236 + p.boundaryId.val

def ProductEdge (p q : ProductState) (a : Bool × Bool) : Prop :=
  R148EqualityTailRealization.Edge p.eqState q.eqState a ∧
    boundaryTransition p.boundaryId a.1 = q.boundaryId

instance productEdge_decidable (p q : ProductState) (a : Bool × Bool) :
    Decidable (ProductEdge p q a) := by
  unfold ProductEdge
  infer_instance

inductive ProductTrace : ProductState → PairWord → ProductState → Prop
  | nil (p : ProductState) : ProductTrace p [] p
  | cons {p m q : ProductState} {a : Bool × Bool} {w : PairWord} :
      ProductEdge p m a → ProductTrace m w q → ProductTrace p (a :: w) q

def boundaryFold (b : BoundaryId) (w : PairWord) : BoundaryId :=
  w.foldl (fun b a => boundaryTransition b a.1) b

theorem productTrace_boundaryFold {p q : ProductState} {w : PairWord}
    (ht : ProductTrace p w q) :
    boundaryFold p.boundaryId w = q.boundaryId := by
  induction ht with
  | nil => rfl
  | cons he ht ih =>
      simpa [boundaryFold, List.foldl, he.2] using ih

structure GoodRow where
  source : ProductState
  distance : ℕ
  leftDigit : Bool
  rightDigit : Bool
  target : ProductState
  targetDistance : ℕ
deriving DecidableEq

def GoodRow.localCheck (r : GoodRow) : Prop :=
  (r.distance = 0 → r.source.boundaryId = emptyBoundaryId) ∧
  (0 < r.distance →
    ProductEdge r.source r.target (r.leftDigit, r.rightDigit) ∧
      r.targetDistance < r.distance)

instance goodRowLocalCheckDecidable (r : GoodRow) : Decidable (r.localCheck) := by
  unfold GoodRow.localCheck
  infer_instance

def GoodRow.Valid (lookup : ℕ → Option GoodRow)
    (p : ProductState) (r : GoodRow) : Prop :=
  r.source = p ∧
  (r.distance = 0 → p.boundaryId = emptyBoundaryId) ∧
  (0 < r.distance →
    ProductEdge p r.target (r.leftDigit, r.rightDigit) ∧
      r.targetDistance < r.distance ∧
      ∃ next : GoodRow,
        lookup (productNode r.target) = some next ∧
        next.source = r.target ∧ next.distance = r.targetDistance)

def GoodLookupCertificate (lookup : ℕ → Option GoodRow) : Prop :=
  ∀ (p : ProductState) (r : GoodRow),
    lookup (productNode p) = some r → GoodRow.Valid lookup p r

theorem goodLookup_productTrace_to_empty
    (lookup : ℕ → Option GoodRow)
    (hvalid : GoodLookupCertificate lookup) :
    ∀ (p : ProductState) (r : GoodRow),
      lookup (productNode p) = some r →
        ∃ (w : PairWord) (q : ProductState),
          q.boundaryId = emptyBoundaryId ∧ ProductTrace p w q := by
  have aux : ∀ n : ℕ, ∀ (p : ProductState) (r : GoodRow),
      r.distance = n → lookup (productNode p) = some r →
        ∃ (w : PairWord) (q : ProductState),
          q.boundaryId = emptyBoundaryId ∧ ProductTrace p w q := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p r hn hpr
      obtain ⟨hsource, hzero, hpositive⟩ := hvalid p r hpr
      by_cases hz : r.distance = 0
      · exact ⟨[], p, hzero hz, ProductTrace.nil p⟩
      · obtain ⟨hedge, hlt, next, hnext, hnextsource, hnextdist⟩ :=
          hpositive (Nat.pos_of_ne_zero hz)
        have hnextlt : next.distance < n := by omega
        obtain ⟨w, q, hqempty, htrace⟩ :=
          ih next.distance hnextlt r.target next rfl hnext
        exact ⟨(r.leftDigit, r.rightDigit) :: w, q, hqempty,
          ProductTrace.cons hedge htrace⟩
  intro p r hpr
  exact aux r.distance p r rfl hpr

theorem goodLookup_boundaryFold_to_empty
    (lookup : ℕ → Option GoodRow)
    (hvalid : GoodLookupCertificate lookup)
    (p : ProductState) (r : GoodRow)
    (hpr : lookup (productNode p) = some r) :
    ∃ w : PairWord, boundaryFold p.boundaryId w = emptyBoundaryId := by
  obtain ⟨w, q, hqempty, htrace⟩ :=
    goodLookup_productTrace_to_empty lookup hvalid p r hpr
  exact ⟨w, (productTrace_boundaryFold htrace).trans hqempty⟩

/- A representation-independent balanced lookup tree.  The generated
   20,249-row table can be emitted as this tree keyed by `productNode`;
   lookup follows one comparison per tree level instead of reducing a
   20k-entry linear vector for every certificate row. -/
inductive GoodLookupTree where
  | empty
  | leaf (key : ℕ) (row : GoodRow)
  | branch (pivot : ℕ) (left right : GoodLookupTree)

def GoodLookupTree.lookup : GoodLookupTree → ℕ → Option GoodRow
  | .empty, _ => none
  | .leaf key row, k => if k = key then some row else none
  | .branch pivot left right, k =>
      if k < pivot then lookup left k else lookup right k

/- First literal batch (32 Good rows), generated from the frozen JSON.
   These are actual row values, not a claim that the complete lookup
   certificate has already been checked. -/
def firstGoodRow_000 : GoodRow :=
  { source := ⟨0, 2⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 6⟩
    targetDistance := 2 }
/-- JSON node id 2; target node id 16526. -/
theorem firstGoodRow_000_checked : GoodRow.localCheck firstGoodRow_000 := by
  decide +kernel

def firstGoodRow_001 : GoodRow :=
  { source := ⟨0, 4⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 10⟩
    targetDistance := 2 }
/-- JSON node id 4; target node id 16530. -/
theorem firstGoodRow_001_checked : GoodRow.localCheck firstGoodRow_001 := by
  decide +kernel

def firstGoodRow_002 : GoodRow :=
  { source := ⟨0, 6⟩
    distance := 2
    leftDigit := true
    rightDigit := false
    target := ⟨70, 14⟩
    targetDistance := 1 }
/-- JSON node id 6; target node id 16534. -/
theorem firstGoodRow_002_checked : GoodRow.localCheck firstGoodRow_002 := by
  decide +kernel

def firstGoodRow_003 : GoodRow :=
  { source := ⟨0, 8⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 18⟩
    targetDistance := 2 }
/-- JSON node id 8; target node id 16538. -/
theorem firstGoodRow_003_checked : GoodRow.localCheck firstGoodRow_003 := by
  decide +kernel

def firstGoodRow_004 : GoodRow :=
  { source := ⟨0, 10⟩
    distance := 2
    leftDigit := true
    rightDigit := false
    target := ⟨70, 14⟩
    targetDistance := 1 }
/-- JSON node id 10; target node id 16534. -/
theorem firstGoodRow_004_checked : GoodRow.localCheck firstGoodRow_004 := by
  decide +kernel

def firstGoodRow_005 : GoodRow :=
  { source := ⟨0, 12⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 25⟩
    targetDistance := 2 }
/-- JSON node id 12; target node id 16545. -/
theorem firstGoodRow_005_checked : GoodRow.localCheck firstGoodRow_005 := by
  decide +kernel

def firstGoodRow_006 : GoodRow :=
  { source := ⟨0, 14⟩
    distance := 1
    leftDigit := true
    rightDigit := false
    target := ⟨70, 29⟩
    targetDistance := 0 }
/-- JSON node id 14; target node id 16549. -/
theorem firstGoodRow_006_checked : GoodRow.localCheck firstGoodRow_006 := by
  decide +kernel

def firstGoodRow_007 : GoodRow :=
  { source := ⟨0, 15⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 31⟩
    targetDistance := 2 }
/-- JSON node id 15; target node id 16551. -/
theorem firstGoodRow_007_checked : GoodRow.localCheck firstGoodRow_007 := by
  decide +kernel

def firstGoodRow_008 : GoodRow :=
  { source := ⟨0, 16⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 32⟩
    targetDistance := 2 }
/-- JSON node id 16; target node id 16552. -/
theorem firstGoodRow_008_checked : GoodRow.localCheck firstGoodRow_008 := by
  decide +kernel

def firstGoodRow_009 : GoodRow :=
  { source := ⟨0, 18⟩
    distance := 2
    leftDigit := true
    rightDigit := false
    target := ⟨70, 34⟩
    targetDistance := 1 }
/-- JSON node id 18; target node id 16554. -/
theorem firstGoodRow_009_checked : GoodRow.localCheck firstGoodRow_009 := by
  decide +kernel

def firstGoodRow_010 : GoodRow :=
  { source := ⟨0, 20⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 36⟩
    targetDistance := 2 }
/-- JSON node id 20; target node id 16556. -/
theorem firstGoodRow_010_checked : GoodRow.localCheck firstGoodRow_010 := by
  decide +kernel

def firstGoodRow_011 : GoodRow :=
  { source := ⟨0, 23⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 18⟩
    targetDistance := 2 }
/-- JSON node id 23; target node id 16538. -/
theorem firstGoodRow_011_checked : GoodRow.localCheck firstGoodRow_011 := by
  decide +kernel

def firstGoodRow_012 : GoodRow :=
  { source := ⟨0, 25⟩
    distance := 2
    leftDigit := true
    rightDigit := false
    target := ⟨70, 14⟩
    targetDistance := 1 }
/-- JSON node id 25; target node id 16534. -/
theorem firstGoodRow_012_checked : GoodRow.localCheck firstGoodRow_012 := by
  decide +kernel

def firstGoodRow_013 : GoodRow :=
  { source := ⟨0, 27⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 25⟩
    targetDistance := 2 }
/-- JSON node id 27; target node id 16545. -/
theorem firstGoodRow_013_checked : GoodRow.localCheck firstGoodRow_013 := by
  decide +kernel

def firstGoodRow_014 : GoodRow :=
  { source := ⟨0, 29⟩
    distance := 0
    leftDigit := true
    rightDigit := false
    target := ⟨0, 29⟩
    targetDistance := 0 }
/-- JSON node id 29; target node id 29. -/
theorem firstGoodRow_014_checked : GoodRow.localCheck firstGoodRow_014 := by
  decide +kernel

def firstGoodRow_015 : GoodRow :=
  { source := ⟨0, 30⟩
    distance := 2
    leftDigit := true
    rightDigit := false
    target := ⟨70, 46⟩
    targetDistance := 1 }
/-- JSON node id 30; target node id 16566. -/
theorem firstGoodRow_015_checked : GoodRow.localCheck firstGoodRow_015 := by
  decide +kernel

def firstGoodRow_016 : GoodRow :=
  { source := ⟨0, 31⟩
    distance := 2
    leftDigit := true
    rightDigit := false
    target := ⟨70, 48⟩
    targetDistance := 1 }
/-- JSON node id 31; target node id 16568. -/
theorem firstGoodRow_016_checked : GoodRow.localCheck firstGoodRow_016 := by
  decide +kernel

def firstGoodRow_017 : GoodRow :=
  { source := ⟨0, 32⟩
    distance := 2
    leftDigit := true
    rightDigit := false
    target := ⟨70, 50⟩
    targetDistance := 1 }
/-- JSON node id 32; target node id 16570. -/
theorem firstGoodRow_017_checked : GoodRow.localCheck firstGoodRow_017 := by
  decide +kernel

def firstGoodRow_018 : GoodRow :=
  { source := ⟨0, 33⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 52⟩
    targetDistance := 2 }
/-- JSON node id 33; target node id 16572. -/
theorem firstGoodRow_018_checked : GoodRow.localCheck firstGoodRow_018 := by
  decide +kernel

def firstGoodRow_019 : GoodRow :=
  { source := ⟨0, 34⟩
    distance := 1
    leftDigit := true
    rightDigit := false
    target := ⟨70, 29⟩
    targetDistance := 0 }
/-- JSON node id 34; target node id 16549. -/
theorem firstGoodRow_019_checked : GoodRow.localCheck firstGoodRow_019 := by
  decide +kernel

def firstGoodRow_020 : GoodRow :=
  { source := ⟨0, 35⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 18⟩
    targetDistance := 2 }
/-- JSON node id 35; target node id 16538. -/
theorem firstGoodRow_020_checked : GoodRow.localCheck firstGoodRow_020 := by
  decide +kernel

def firstGoodRow_021 : GoodRow :=
  { source := ⟨0, 36⟩
    distance := 2
    leftDigit := true
    rightDigit := false
    target := ⟨70, 14⟩
    targetDistance := 1 }
/-- JSON node id 36; target node id 16534. -/
theorem firstGoodRow_021_checked : GoodRow.localCheck firstGoodRow_021 := by
  decide +kernel

def firstGoodRow_022 : GoodRow :=
  { source := ⟨0, 37⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 25⟩
    targetDistance := 2 }
/-- JSON node id 37; target node id 16545. -/
theorem firstGoodRow_022_checked : GoodRow.localCheck firstGoodRow_022 := by
  decide +kernel

def firstGoodRow_023 : GoodRow :=
  { source := ⟨0, 38⟩
    distance := 2
    leftDigit := true
    rightDigit := false
    target := ⟨70, 57⟩
    targetDistance := 1 }
/-- JSON node id 38; target node id 16577. -/
theorem firstGoodRow_023_checked : GoodRow.localCheck firstGoodRow_023 := by
  decide +kernel

def firstGoodRow_024 : GoodRow :=
  { source := ⟨0, 39⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 59⟩
    targetDistance := 2 }
/-- JSON node id 39; target node id 16579. -/
theorem firstGoodRow_024_checked : GoodRow.localCheck firstGoodRow_024 := by
  decide +kernel

def firstGoodRow_025 : GoodRow :=
  { source := ⟨0, 40⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 60⟩
    targetDistance := 2 }
/-- JSON node id 40; target node id 16580. -/
theorem firstGoodRow_025_checked : GoodRow.localCheck firstGoodRow_025 := by
  decide +kernel

def firstGoodRow_026 : GoodRow :=
  { source := ⟨0, 41⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 61⟩
    targetDistance := 2 }
/-- JSON node id 41; target node id 16581. -/
theorem firstGoodRow_026_checked : GoodRow.localCheck firstGoodRow_026 := by
  decide +kernel

def firstGoodRow_027 : GoodRow :=
  { source := ⟨0, 42⟩
    distance := 6
    leftDigit := true
    rightDigit := false
    target := ⟨70, 62⟩
    targetDistance := 5 }
/-- JSON node id 42; target node id 16582. -/
theorem firstGoodRow_027_checked : GoodRow.localCheck firstGoodRow_027 := by
  decide +kernel

def firstGoodRow_028 : GoodRow :=
  { source := ⟨0, 43⟩
    distance := 3
    leftDigit := true
    rightDigit := false
    target := ⟨70, 64⟩
    targetDistance := 2 }
/-- JSON node id 43; target node id 16584. -/
theorem firstGoodRow_028_checked : GoodRow.localCheck firstGoodRow_028 := by
  decide +kernel

def firstGoodRow_029 : GoodRow :=
  { source := ⟨0, 44⟩
    distance := 6
    leftDigit := true
    rightDigit := false
    target := ⟨70, 66⟩
    targetDistance := 5 }
/-- JSON node id 44; target node id 16586. -/
theorem firstGoodRow_029_checked : GoodRow.localCheck firstGoodRow_029 := by
  decide +kernel

def firstGoodRow_030 : GoodRow :=
  { source := ⟨0, 45⟩
    distance := 2
    leftDigit := true
    rightDigit := false
    target := ⟨70, 46⟩
    targetDistance := 1 }
/-- JSON node id 45; target node id 16566. -/
theorem firstGoodRow_030_checked : GoodRow.localCheck firstGoodRow_030 := by
  decide +kernel

def firstGoodRow_031 : GoodRow :=
  { source := ⟨0, 46⟩
    distance := 2
    leftDigit := true
    rightDigit := false
    target := ⟨70, 48⟩
    targetDistance := 1 }
/-- JSON node id 46; target node id 16568. -/
theorem firstGoodRow_031_checked : GoodRow.localCheck firstGoodRow_031 := by
  decide +kernel

def firstGoodBatch : Fin 32 → GoodRow :=
  ![
    firstGoodRow_000,
    firstGoodRow_001,
    firstGoodRow_002,
    firstGoodRow_003,
    firstGoodRow_004,
    firstGoodRow_005,
    firstGoodRow_006,
    firstGoodRow_007,
    firstGoodRow_008,
    firstGoodRow_009,
    firstGoodRow_010,
    firstGoodRow_011,
    firstGoodRow_012,
    firstGoodRow_013,
    firstGoodRow_014,
    firstGoodRow_015,
    firstGoodRow_016,
    firstGoodRow_017,
    firstGoodRow_018,
    firstGoodRow_019,
    firstGoodRow_020,
    firstGoodRow_021,
    firstGoodRow_022,
    firstGoodRow_023,
    firstGoodRow_024,
    firstGoodRow_025,
    firstGoodRow_026,
    firstGoodRow_027,
    firstGoodRow_028,
    firstGoodRow_029,
    firstGoodRow_030,
    firstGoodRow_031
  ]

theorem firstGoodBatch_checked (i : Fin 32) :
    GoodRow.localCheck (firstGoodBatch i) := by
  fin_cases i
  · exact firstGoodRow_000_checked
  · exact firstGoodRow_001_checked
  · exact firstGoodRow_002_checked
  · exact firstGoodRow_003_checked
  · exact firstGoodRow_004_checked
  · exact firstGoodRow_005_checked
  · exact firstGoodRow_006_checked
  · exact firstGoodRow_007_checked
  · exact firstGoodRow_008_checked
  · exact firstGoodRow_009_checked
  · exact firstGoodRow_010_checked
  · exact firstGoodRow_011_checked
  · exact firstGoodRow_012_checked
  · exact firstGoodRow_013_checked
  · exact firstGoodRow_014_checked
  · exact firstGoodRow_015_checked
  · exact firstGoodRow_016_checked
  · exact firstGoodRow_017_checked
  · exact firstGoodRow_018_checked
  · exact firstGoodRow_019_checked
  · exact firstGoodRow_020_checked
  · exact firstGoodRow_021_checked
  · exact firstGoodRow_022_checked
  · exact firstGoodRow_023_checked
  · exact firstGoodRow_024_checked
  · exact firstGoodRow_025_checked
  · exact firstGoodRow_026_checked
  · exact firstGoodRow_027_checked
  · exact firstGoodRow_028_checked
  · exact firstGoodRow_029_checked
  · exact firstGoodRow_030_checked
  · exact firstGoodRow_031_checked

end RauzyN4.R148GoodRouteCertificate

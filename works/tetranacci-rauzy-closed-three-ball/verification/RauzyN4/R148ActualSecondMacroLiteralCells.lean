import RauzyN4.R148ActualFirstMacroOpenRetention
import RauzyN4.R148ActualStoppingLayerHit
import Mathlib.Tactic

/-!
Literal actual second-macro cut (frozen archive `cutRows[1]`).

This file records the fourteen complete stopping cells in the exact
`cellRows` order: indices 2 and 9 are the two new cells and the remaining
twelve are the old cells.  The binary tapes, stopping certificates, and
layer-HIT statement are all about the actual `OriginalStopping` words.

The archive also records 61 rows with `originalPredecessor = true`.  They
are copied below as an explicit `Fin 61` family.  This family is kept
separate from the fourteen selected cells: the twelve old selected cells
are included in it, while the two new cells are not.  Consequently a
fourteen-cell union is not silently called the whole predecessor domain.

No open-side, three-ball, or fundamental-group conclusion is made here.
-/

noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualSecondMacroLiteralCells
open OriginalStopping AffineCylinderInteriors
open RauzyN4.R148ActualStoppingLayerHit

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- The fourteen literal complete blocks, in frozen `cellRows` order. -/
def secondCutCell : Fin 14 → OriginalStopping.Blocks :=
  ![
    [0,1,2,0,0,1,1,0,0,0],
    [0,1,2,0,0,1,1,0,1],
    [0,1,2,0,0,1,2,0,0],
    [0,1,2,0,0,1,2,1],
    [0,1,2,0,0,1,2,2],
    [0,1,2,0,0,1,2,3],
    [0,1,2,0,0,1,3,0],
    [0,1,2,0,0,1,3,1],
    [0,1,2,0,0,1,3,2],
    [0,1,2,0,2,1,1,0],
    [0,1,2,0,2,1,2],
    [0,1,2,0,2,1,3],
    [2,1,1,1,1,0,0,2],
    [2,1,1,1,2,0,1]
  ]

/-- Capitalized compatibility alias for consumers that use the macro table
name as a type-like identifier. -/
abbrev SecondCutCell : Fin 14 → OriginalStopping.Blocks := secondCutCell

/-- Exact binary tape for every literal cell. -/
theorem second_cut_complete_binary_tapes :
    ∀ i : Fin 14, (word (secondCutCell i)).map Prod.snd =
      (![ 
        [false,true,false,true,true,false,false,false,true,false,true,false,false,false,false],
        [false,true,false,true,true,false,false,false,true,false,true,false,false,true,false],
        [false,true,false,true,true,false,false,false,true,false,true,true,false,false,false],
        [false,true,false,true,true,false,false,false,true,false,true,true,false,true,false],
        [false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,false],
        [false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,true,false],
        [false,true,false,true,true,false,false,false,true,false,true,true,true,false,false],
        [false,true,false,true,true,false,false,false,true,false,true,true,true,false,true,false],
        [false,true,false,true,true,false,false,false,true,false,true,true,true,false,true,true,false],
        [false,true,false,true,true,false,false,true,true,false,true,false,true,false,false],
        [false,true,false,true,true,false,false,true,true,false,true,false,true,true,false],
        [false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,false],
        [true,true,false,true,false,true,false,true,false,true,false,false,false,true,true,false],
        [true,true,false,true,false,true,false,true,false,true,true,false,false,true,false]
      ] : Fin 14 → List Bool) i := by
  decide

/-- Every selected literal cell is an actual member of `StopsAt 15`. -/
theorem second_cut_cells_stopsAt_fifteen (i : Fin 14) :
    StopsAt 15 (secondCutCell i) := by
  fin_cases i <;> refine ⟨by decide, by decide, ?_⟩ <;> intro _ <;> decide

def secondCutWords : Finset OriginalStopping.Blocks :=
  Finset.univ.image secondCutCell

theorem second_cut_words_card : secondCutWords.card = 14 := by
  decide

theorem second_cut_words_subset_stopping_fifteen :
    secondCutWords ⊆ stoppingWords 15 := by
  intro b hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
  exact (mem_stoppingWords 15 (secondCutCell i)).mpr
    (second_cut_cells_stopsAt_fifteen i)

/-- The literal closed union of the fourteen complete selected cells. -/
def secondCutUnion : Set stablePlane :=
  R148ActualStoppingLayerHit.selectedLayer secondCutWords

theorem second_cut_union_eq_fourteen_complete_cells :
    secondCutUnion = ⋃ i : Fin 14, planeCell (secondCutCell i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Set.mem_iUnion.mpr ⟨i, hxb⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion₂.mpr
      ⟨secondCutCell i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

/-- The actual open region cut out by the literal fourteen-cell union. -/
def secondMacroU0 : Set stablePlane := interior secondCutUnion

/-- The two frozen new cells (cell indices 2 and 9). -/
def secondNewIndex : Fin 2 → Fin 14 := ![2,9]

def secondMacroNew0 : OriginalStopping.Blocks := secondCutCell 2

def secondMacroNew1 : OriginalStopping.Blocks := secondCutCell 9

def secondNewWords : Finset OriginalStopping.Blocks :=
  Finset.univ.image (fun i : Fin 2 => secondCutCell (secondNewIndex i))

/-- The twelve frozen old cells, in their `oldCellIndices` order. -/
def secondOldIndex : Fin 12 → Fin 14 := ![0,1,3,4,5,6,7,8,10,11,12,13]

def secondOldWords : Finset OriginalStopping.Blocks :=
  Finset.univ.image (fun i : Fin 12 => secondCutCell (secondOldIndex i))

theorem second_new_index_values :
    secondNewIndex 0 = 2 ∧ secondNewIndex 1 = 9 := by
  decide

theorem second_old_index_values :
    secondOldIndex 0 = 0 ∧ secondOldIndex 1 = 1 ∧
      secondOldIndex 2 = 3 ∧ secondOldIndex 3 = 4 ∧
      secondOldIndex 4 = 5 ∧ secondOldIndex 5 = 6 ∧
      secondOldIndex 6 = 7 ∧ secondOldIndex 7 = 8 ∧
      secondOldIndex 8 = 10 ∧ secondOldIndex 9 = 11 ∧
      secondOldIndex 10 = 12 ∧ secondOldIndex 11 = 13 := by
  decide

/-- The whole stopping-layer HIT equivalence for this exact finite union. -/
theorem second_macro_U0_hit_iff (y : stablePlane)
    (hy : y ∈ interior (planeTranslate 0)) :
    y ∈ secondMacroU0 ↔
      ∀ b ∈ stoppingWords 15, y ∈ planeCell b → b ∈ secondCutWords := by
  simpa [secondMacroU0, secondCutUnion,
    R148ActualStoppingLayerHit.selectedLayer] using
    (R148ActualStoppingLayerHit.stopping_layer_hit_iff
      15 secondCutWords second_cut_words_subset_stopping_fifteen y hy)

/-- Equivalent HIT formulation through the complete all-source star. -/
theorem second_macro_U0_hitStar_iff (y : stablePlane)
    (hy : y ∈ interior (planeTranslate 0)) :
    y ∈ secondMacroU0 ↔ hitStar 15 y ⊆ secondCutWords := by
  simpa [secondMacroU0, secondCutUnion,
    R148ActualStoppingLayerHit.selectedLayer] using
    (R148ActualStoppingLayerHit.stopping_layer_hitStar_iff
      15 secondCutWords second_cut_words_subset_stopping_fifteen y hy)

/-! The 61 actual predecessor words from `candidateRows` with
`originalPredecessor = true`.  Comments retain the exact binary tape. -/

def secondPredecessorCell : Fin 61 → OriginalStopping.Blocks :=
  ![
    [2,1,3,3,2],                 -- 0  1101011101110110
    [0,1,2,3,2,2],               -- 1  0101101110110110
    [2,1,3,1,3],                 -- 2  110101110101110
    [2,1,3,1,0,0,1],             -- 3  110101110100010
    [2,1,3,1,0,0,2],             -- 4  1101011101000110
    [2,1,3,1,0,0,3],             -- 5  11010111010001110
    [2,1,3,1,0,0,0,0],           -- 6  110101110100000
    [2,1,3,1,0,0,0,1],           -- 7  1101011101000010
    [2,1,3,1,0,0,0,2],           -- 8  11010111010000110
    [2,1,3,1,0,0,0,3],           -- 9  110101110100001110
    [0,1,2,3,0,0,2],             -- 10 010110111000110
    [0,1,2,3,0,0,3],             -- 11 0101101110001110
    [0,1,2,3,0,0,1,0],           -- 12 010110111000100
    [0,1,2,3,0,0,0,1],           -- 13 010110111000010
    [0,1,2,3,0,0,0,2],           -- 14 0101101110000110
    [0,1,2,3,0,0,0,3],           -- 15 01011011100001110
    [0,1,2,3,0,0,0,0,0],         -- 16 010110111000000
    [2,1,1,1,2,2],               -- 17 110101010110110
    [2,1,1,1,2,3],               -- 18 1101010101101110
    [2,1,1,1,2,0,1],             -- 19 110101010110010
    [0,1,2,0,2,1,2],             -- 20 010110011010110
    [0,1,2,0,2,1,3],             -- 21 0101100110101110
    [0,1,2,0,2,1,0,1],           -- 22 010110011010010
    [0,1,2,0,0,1,3,0],           -- 23 010110001011100
    [0,1,2,0,0,1,3,1],           -- 24 0101100010111010
    [0,1,2,0,0,1,3,2],           -- 25 01011000101110110
    [0,1,2,0,0,1,3,3],           -- 26 010110001011101110
    [0,1,2,0,0,1,2,1],           -- 27 010110001011010
    [0,1,2,0,0,1,2,2],           -- 28 0101100010110110
    [0,1,2,0,0,1,2,3],           -- 29 01011000101101110
    [0,1,2,0,0,0,0,3,0],         -- 30 010110000011100
    [0,1,2,0,0,0,0,3,1],         -- 31 0101100000111010
    [0,1,2,0,0,0,0,3,2],         -- 32 01011000001110110
    [0,1,2,0,0,0,0,3,3],         -- 33 010110000011101110
    [0,1,2,0,0,1,1,0,1],         -- 34 010110001010010
    [0,1,2,0,0,1,1,0,2],         -- 35 0101100010100110
    [0,1,2,0,0,1,1,0,3],         -- 36 01011000101001110
    [0,1,2,0,0,1,1,0,0,0],       -- 37 010110001010000
    [0,1,2,0,0,1,1,0,0,1],       -- 38 0101100010100010
    [0,1,2,0,0,1,1,0,0,2],       -- 39 01011000101000110
    [0,1,2,0,0,1,1,0,0,3],       -- 40 010110001010001110
    [0,1,2,0,0,0,0,1,1,0],       -- 41 010110000010100
    [0,1,2,0,0,0,0,1,1,1],       -- 42 0101100000101010
    [0,1,2,0,0,0,0,1,1,2],       -- 43 01011000001010110
    [0,1,2,0,0,0,0,1,1,3],       -- 44 010110000010101110
    [2,1,1,1,1,0,0,2],           -- 45 1101010101000110
    [2,1,1,1,1,0,0,3],           -- 46 11010101010001110
    [0,1,2,0,2,0,0,0,2],         -- 47 0101100110000110
    [0,1,2,0,2,0,0,0,3],         -- 48 01011001100001110
    [0,1,2,0,0,1,0,1,2],         -- 49 0101100010010110
    [0,1,2,0,0,1,0,1,3],         -- 50 01011000100101110
    [0,1,2,0,0,1,0,0,0,2],       -- 51 0101100010000110
    [0,1,2,0,0,1,0,0,0,3],       -- 52 01011000100001110
    [0,1,2,0,0,0,0,0,0,1,0],     -- 53 010110000000100
    [0,1,2,0,0,0,0,0,0,1,1],     -- 54 0101100000001010
    [0,1,2,0,0,0,0,0,0,1,2],     -- 55 01011000000010110
    [0,1,2,0,0,0,0,0,0,1,3],     -- 56 010110000000101110
    [0,1,2,0,0,3,0,0,0],         -- 57 010110001110000
    [0,1,2,0,0,3,0,0,1],         -- 58 0101100011100010
    [0,1,2,0,0,3,0,0,2],         -- 59 01011000111000110
    [0,1,2,0,0,3,0,0,3]          -- 60 010110001110001110
  ]

/-- Exact binary tapes for all sixty-one actual predecessor words. -/
theorem second_predecessor_binary_tapes :
    ∀ i : Fin 61, (word (secondPredecessorCell i)).map Prod.snd =
      (![ 
      [true,true,false,true,false,true,true,true,false,true,true,true,false,true,true,false],
      [false,true,false,true,true,false,true,true,true,false,true,true,false,true,true,false],
      [true,true,false,true,false,true,true,true,false,true,false,true,true,true,false],
      [true,true,false,true,false,true,true,true,false,true,false,false,false,true,false],
      [true,true,false,true,false,true,true,true,false,true,false,false,false,true,true,false],
      [true,true,false,true,false,true,true,true,false,true,false,false,false,true,true,true,false],
      [true,true,false,true,false,true,true,true,false,true,false,false,false,false,false],
      [true,true,false,true,false,true,true,true,false,true,false,false,false,false,true,false],
      [true,true,false,true,false,true,true,true,false,true,false,false,false,false,true,true,false],
      [true,true,false,true,false,true,true,true,false,true,false,false,false,false,true,true,true,false],
      [false,true,false,true,true,false,true,true,true,false,false,false,true,true,false],
      [false,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false],
      [false,true,false,true,true,false,true,true,true,false,false,false,true,false,false],
      [false,true,false,true,true,false,true,true,true,false,false,false,false,true,false],
      [false,true,false,true,true,false,true,true,true,false,false,false,false,true,true,false],
      [false,true,false,true,true,false,true,true,true,false,false,false,false,true,true,true,false],
      [false,true,false,true,true,false,true,true,true,false,false,false,false,false,false],
      [true,true,false,true,false,true,false,true,false,true,true,false,true,true,false],
      [true,true,false,true,false,true,false,true,false,true,true,false,true,true,true,false],
      [true,true,false,true,false,true,false,true,false,true,true,false,false,true,false],
      [false,true,false,true,true,false,false,true,true,false,true,false,true,true,false],
      [false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,false],
      [false,true,false,true,true,false,false,true,true,false,true,false,false,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,true,true,false,false],
      [false,true,false,true,true,false,false,false,true,false,true,true,true,false,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,true,true,false,true,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,true,true,false,true,true,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,true,false,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,true,false],
      [false,true,false,true,true,false,false,false,false,false,true,true,true,false,false],
      [false,true,false,true,true,false,false,false,false,false,true,true,true,false,true,false],
      [false,true,false,true,true,false,false,false,false,false,true,true,true,false,true,true,false],
      [false,true,false,true,true,false,false,false,false,false,true,true,true,false,true,true,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,false,false,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,false,false,true,true,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,false,false,false,false],
      [false,true,false,true,true,false,false,false,true,false,true,false,false,false,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,false,false,false,true,true,false],
      [false,true,false,true,true,false,false,false,true,false,true,false,false,false,true,true,true,false],
      [false,true,false,true,true,false,false,false,false,false,true,false,true,false,false],
      [false,true,false,true,true,false,false,false,false,false,true,false,true,false,true,false],
      [false,true,false,true,true,false,false,false,false,false,true,false,true,false,true,true,false],
      [false,true,false,true,true,false,false,false,false,false,true,false,true,false,true,true,true,false],
      [true,true,false,true,false,true,false,true,false,true,false,false,false,true,true,false],
      [true,true,false,true,false,true,false,true,false,true,false,false,false,true,true,true,false],
      [false,true,false,true,true,false,false,true,true,false,false,false,false,true,true,false],
      [false,true,false,true,true,false,false,true,true,false,false,false,false,true,true,true,false],
      [false,true,false,true,true,false,false,false,true,false,false,true,false,true,true,false],
      [false,true,false,true,true,false,false,false,true,false,false,true,false,true,true,true,false],
      [false,true,false,true,true,false,false,false,true,false,false,false,false,true,true,false],
      [false,true,false,true,true,false,false,false,true,false,false,false,false,true,true,true,false],
      [false,true,false,true,true,false,false,false,false,false,false,false,true,false,false],
      [false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,false],
      [false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,false],
      [false,true,false,true,true,false,false,false,false,false,false,false,true,false,true,true,true,false],
      [false,true,false,true,true,false,false,false,true,true,true,false,false,false,false],
      [false,true,false,true,true,false,false,false,true,true,true,false,false,false,true,false],
      [false,true,false,true,true,false,false,false,true,true,true,false,false,false,true,true,false],
      [false,true,false,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false]
      ] : Fin 61 → List Bool) i := by
  decide

theorem second_predecessor_cells_stopsAt_fifteen (i : Fin 61) :
    StopsAt 15 (secondPredecessorCell i) := by
  fin_cases i <;> refine ⟨by decide, by decide, ?_⟩ <;> intro _ <;> decide

def secondPredecessorWords : Finset OriginalStopping.Blocks :=
  Finset.univ.image secondPredecessorCell

theorem second_predecessor_words_subset_stopping_fifteen :
    secondPredecessorWords ⊆ stoppingWords 15 := by
  intro b hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
  exact (mem_stoppingWords 15 (secondPredecessorCell i)).mpr
    (second_predecessor_cells_stopsAt_fifteen i)

theorem second_predecessorCell_injective :
    Function.Injective secondPredecessorCell := by
  decide

theorem second_predecessorWords_card : secondPredecessorWords.card = 61 := by
  decide

def secondPredecessorUnion : Set stablePlane :=
  R148ActualStoppingLayerHit.selectedLayer secondPredecessorWords

theorem second_predecessor_union_eq_sixty_one_complete_cells :
    secondPredecessorUnion = ⋃ i : Fin 61, planeCell (secondPredecessorCell i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Set.mem_iUnion.mpr ⟨i, hxb⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion₂.mpr
      ⟨secondPredecessorCell i,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

/-! The selected fourteen cells are two new cells plus twelve of the
sixty-one predecessor cells.  The following index table is a proof-level
alignment between those two literal lists. -/

def secondOldPredecessorIndex : Fin 12 → Fin 61 :=
  ![37,34,27,28,29,23,24,25,20,21,45,19]

theorem second_old_predecessor_alignment :
    ∀ i : Fin 12,
      secondCutCell (secondOldIndex i) =
        secondPredecessorCell (secondOldPredecessorIndex i) := by
  decide

theorem second_old_words_subset_predecessorWords :
    secondOldWords ⊆ secondPredecessorWords := by
  intro b hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_image.mpr ⟨secondOldPredecessorIndex i,
    Finset.mem_univ _, (second_old_predecessor_alignment i).symm⟩

theorem second_new_words_not_predecessorWords :
    ∀ i : Fin 2,
      secondCutCell (secondNewIndex i) ∉ secondPredecessorWords := by
  decide

def secondWholePredecessorWords : Finset OriginalStopping.Blocks :=
  secondPredecessorWords ∪ secondNewWords

theorem second_whole_predecessor_words_subset_stopping_fifteen :
    secondWholePredecessorWords ⊆ stoppingWords 15 := by
  intro b hb
  simp only [secondWholePredecessorWords, Finset.mem_union] at hb
  rcases hb with hb | hb
  · exact second_predecessor_words_subset_stopping_fifteen hb
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact (mem_stoppingWords 15 (secondCutCell (secondNewIndex i))).mpr
      (second_cut_cells_stopsAt_fifteen (secondNewIndex i))

def secondWholePredecessorUnion : Set stablePlane :=
  R148ActualStoppingLayerHit.selectedLayer secondWholePredecessorWords

theorem second_cut_words_subset_whole_predecessor_words :
    secondCutWords ⊆ secondWholePredecessorWords := by
  decide

theorem second_cut_union_subset_whole_predecessor_union :
    secondCutUnion ⊆ secondWholePredecessorUnion := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr
    ⟨b, second_cut_words_subset_whole_predecessor_words hb, hxb⟩

theorem second_predecessorWords_not_subset_secondCutWords :
    ¬ secondPredecessorWords ⊆ secondCutWords := by
  intro h
  have hmem : secondPredecessorCell 0 ∈ secondPredecessorWords :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  exact (by decide : secondPredecessorCell 0 ∉ secondCutWords) (h hmem)

theorem second_fourteen_selection_not_whole_predecessor_domain :
    ∃ b, b ∈ secondPredecessorWords ∧ b ∉ secondCutWords := by
  refine ⟨secondPredecessorCell 0, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  · decide

/-- HIT for the optional actual 61-plus-2 predecessor union. -/
theorem second_whole_predecessor_union_hit_iff (y : stablePlane)
    (hy : y ∈ interior (planeTranslate 0)) :
    y ∈ interior secondWholePredecessorUnion ↔
      ∀ b ∈ stoppingWords 15, y ∈ planeCell b →
        b ∈ secondWholePredecessorWords := by
  simpa [secondWholePredecessorUnion,
    R148ActualStoppingLayerHit.selectedLayer] using
    (R148ActualStoppingLayerHit.stopping_layer_hit_iff
      15 secondWholePredecessorWords
      second_whole_predecessor_words_subset_stopping_fifteen y hy)

end RauzyN4.R148ActualSecondMacroLiteralCells

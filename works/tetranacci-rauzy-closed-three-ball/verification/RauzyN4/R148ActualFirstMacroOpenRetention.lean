import RauzyN4.R148ActualFirstMacroTripleWitness
import RauzyN4.R148ActualStoppingLayerHit
import Mathlib.Tactic

/-!
UNVERIFIED_BY_NATIVE_WORKER

The FIRST actual triple witness is NOT retained in the interior of the
literal ten-cell union in macro cutRows[0].  There is a genuine omitted
complete StopsAt15 cell containing the same point, with actual bank23
membership.  The accepted all-address stopping-layer non-invasion/HIT
theorem excludes this point from the selected union's interior.
This statement is confined to that literal finite region.  It is not a
claim that the region equals an entire open side or a buffered core, and
does not decide the local open-side fundamental-group objective.
-/

noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualFirstMacroOpenRetention
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortDecomposition
open R148ActualMacroPredecessorNormalization
open R148ActualFirstMacroTripleWitness

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

/-- All ten unchanged full cells, in the exact cutRows[0] order. -/
def firstCutCell : Fin 10 → OriginalStopping.Blocks :=
  ![firstMacroNew0,
    firstMacroNew1,
    firstMacroOld2,
    [0,0,1,1,1,1,0,0,0,3],
    [0,0,1,1,1,1,0,1,0,1],
    [0,0,1,1,1,1,0,1,2],
    [0,0,1,1,1,1,0,2,1],
    [0,0,1,1,1,1,2,1],
    [0,0,1,1,1,1,3,0],
    [1,1,0,3,2,0,1]]

theorem first_cut_complete_binary_tapes :
    ∀ i : Fin 10, (word (firstCutCell i)).map Prod.snd =
      (![ [false,false,true,false,true,false,true,false,true,false,false,false,false,false,true,false],
          [false,false,true,false,true,false,true,false,true,false,false,false,false,false,true,true,false],
          [false,false,true,false,true,false,true,false,true,false,false,false,false,true,true,false],
          [false,false,true,false,true,false,true,false,true,false,false,false,false,true,true,true,false],
          [false,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false],
          [false,false,true,false,true,false,true,false,true,false,false,true,false,true,true,false],
          [false,false,true,false,true,false,true,false,true,false,false,true,true,false,true,false],
          [false,false,true,false,true,false,true,false,true,false,true,true,false,true,false],
          [false,false,true,false,true,false,true,false,true,false,true,true,true,false,false],
          [true,false,true,false,false,true,true,true,false,true,true,false,false,true,false] ] :
        Fin 10 → List Bool) i := by decide

def firstCutWords : Finset OriginalStopping.Blocks := Finset.univ.image firstCutCell

/-- Every cell, including the shorter old cells, is in the SAME actual
complete stopping layer.  No representative-length proxy is used. -/
theorem first_cut_cells_stopsAt_fifteen (i : Fin 10) :
    StopsAt 15 (firstCutCell i) := by
  fin_cases i <;> refine ⟨by decide, by decide, ?_⟩ <;> intro _ <;> decide

theorem first_cut_words_subset_stopping_fifteen :
    firstCutWords ⊆ stoppingWords 15 := by
  intro b hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
  exact (mem_stoppingWords 15 (firstCutCell i)).mpr
    (first_cut_cells_stopsAt_fifteen i)

/-- The literal whole ten-cell union, before taking any interior. -/
def firstCutUnion : Set stablePlane :=
  R148ActualStoppingLayerHit.selectedLayer firstCutWords

theorem first_cut_union_eq_ten_complete_cells :
    firstCutUnion = ⋃ i : Fin 10, planeCell (firstCutCell i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Set.mem_iUnion.mpr ⟨i, hxb⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion₂.mpr
      ⟨firstCutCell i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

def firstMacroU0 : Set stablePlane := interior firstCutUnion

/-- The actual omitted full cell. Its complete bank-point address is
independent of every archived Boolean or nonempty query. -/
def firstTieRejectedWord : OriginalStopping.Blocks := firstTieStem ++ [0,0]

theorem first_tie_rejected_binary_tape :
    (word firstTieRejectedWord).length = 15 ∧
    (word firstTieRejectedWord).map Prod.snd =
      [false,false,true,false,true,false,true,false,true,
        false,false,false,false,false,false] := by decide

theorem first_tie_rejected_stopsAt_fifteen : StopsAt 15 firstTieRejectedWord := by
  refine ⟨by decide, by decide, ?_⟩
  intro _
  decide

theorem first_tie_rejected_word_not_selected :
    firstTieRejectedWord ∉ firstCutWords := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  have hn : ∀ i : Fin 10, firstCutCell i ≠ firstTieRejectedWord := by decide
  exact hn i hi

/-- The SAME actual point, proven by the complete affine formula and a
finite integer equality, lies in the omitted cell's entire bank23 image. -/
theorem first_tie_point_eq_rejected_word_bank :
    firstTiePoint = wordHomeomorph (word firstTieRejectedWord) (kernelPoint 23) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word firstMacroOld2)
      (Coloured.Kernel.witnessPoint 23) =
    RauzyN4.affineWord (word firstTieRejectedWord) (Coloured.Kernel.witnessPoint 23)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint, affineWord_rationalPoint]
  exact congrArg Coloured.Kernel.rationalPoint (by decide)

theorem first_tie_point_mem_rejected_whole_cell :
    firstTiePoint ∈ planeCell firstTieRejectedWord := by
  rw [first_tie_point_eq_rejected_word_bank]
  exact kernelPoint_image_mem firstTieRejectedWord 23

/-- A genuine entire-cell exclusion. The omitted cell's relative interior
cannot invade ANY of the ten selected complete cells. -/
theorem rejected_cell_interior_disjoint_ten_cell_union :
    Disjoint (interior (planeCell firstTieRejectedWord)) firstCutUnion := by
  apply Set.disjoint_left.mpr
  intro x hx hU
  obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hU
  have hr : firstTieRejectedWord ∈ stoppingWords 15 :=
    (mem_stoppingWords 15 firstTieRejectedWord).mpr
      first_tie_rejected_stopsAt_fifteen
  have hne : firstTieRejectedWord ≠ b := by
    intro he
    exact first_tie_rejected_word_not_selected (he.symm ▸ hb)
  exact Set.disjoint_left.mp
    (R148ActualStoppingLayerHit.stopping_layer_non_invasion
      15 firstTieRejectedWord b hr
        (first_cut_words_subset_stopping_fifteen hb) hne) hx hxb

/-- Negative retention for the specified finite region, using the SAME
whole stopping-layer HIT theorem and its original inclusion predicates. -/
theorem first_tie_point_not_mem_first_macro_U0 : firstTiePoint ∉ firstMacroU0 := by
  intro hU
  have hall := R148ActualStoppingLayerHit.all_hits_selected_of_mem_interior
    15 firstCutWords first_cut_words_subset_stopping_fifteen firstTiePoint hU
  have hr : firstTieRejectedWord ∈ stoppingWords 15 :=
    (mem_stoppingWords 15 firstTieRejectedWord).mpr
      first_tie_rejected_stopsAt_fifteen
  exact first_tie_rejected_word_not_selected
    (hall firstTieRejectedWord hr first_tie_point_mem_rejected_whole_cell)

theorem first_tie_point_mem_ten_cell_union : firstTiePoint ∈ firstCutUnion := by
  rw [first_cut_union_eq_ten_complete_cells]
  refine Set.mem_iUnion.mpr ⟨0, ?_⟩
  exact first_tie_point_whole_memberships.1

/-- The shared closed triple point is an actual frontier point of this
particular ten-cell union; its closed membership is not open retention. -/
theorem first_tie_point_mem_frontier_ten_cell_union :
    firstTiePoint ∈ frontier firstCutUnion := by
  change firstTiePoint ∈ closure firstCutUnion ∧
    firstTiePoint ∉ interior firstCutUnion
  exact ⟨subset_closure first_tie_point_mem_ten_cell_union,
    first_tie_point_not_mem_first_macro_U0⟩

/-- The closed triple's unique point is removed by this precise open cut. -/
theorem first_tie_triple_open_cut_eq_empty :
    firstTieTriple ∩ firstMacroU0 = ∅ := by
  rw [first_tie_triple_whole_singleton]
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hU⟩
  obtain rfl := mem_singleton_iff.mp hx
  exact first_tie_point_not_mem_first_macro_U0 hU

theorem first_tie_second_cross_piece_open_cut_eq_empty :
    (planeCell firstMacroNew1 ∩ planeCell firstMacroOld2) ∩ firstMacroU0 = ∅ := by
  rw [first_tie_second_cross_piece_whole_singleton]
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hU⟩
  obtain rfl := mem_singleton_iff.mp hx
  exact first_tie_point_not_mem_first_macro_U0 hU

end RauzyN4.R148ActualFirstMacroOpenRetention

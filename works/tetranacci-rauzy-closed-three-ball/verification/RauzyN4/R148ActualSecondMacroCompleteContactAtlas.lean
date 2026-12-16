import RauzyN4.R148ActualSecondMacroFirstCrossContacts
import RauzyN4.R148ActualSecondMacroSecondCrossContacts
import RauzyN4.R148ActualSecondMacroSupportOpenPort
import RauzyN4.R148ActualCofinalStoppingCores

/-! All twenty-four WHOLE new/old contacts of the literal second macro.
The 61 listed predecessors have exactly this attachment to the two new
cells. Every one of the 63 whole cells is certified internal by the actual
boundary observer; their complete compact union has one positive buffer.

The return-colour entries below are exact full carriers, not a completed
topological classification. The literal 61-word list is not identified with
the semantic original predecessor predicate. This file proves neither a
local open-side fundamental-group zero map nor a three-ball theorem. -/
noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualSecondMacroCompleteContactAtlas
open OriginalStopping AffineCylinderInteriors
open R148ActualSecondMacroLiteralCells
open R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroFirstCrossContacts
open R148ActualSecondMacroSecondCrossContacts
open R148ActualSecondMacroSupportOpenPort
open R148ActualMacroPredecessorNormalization R148MacroReturnContactModels
open R148FullReturnContactNormalization
open R148ActualRecursivePortRootIdentifications
open R148ActualCofinalStoppingCores

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- All twelve old contacts with the first new cell, in the literal order. -/
def secondNew0OldModel : Fin 12 → Set stablePlane :=
  ![
    wordHomeomorph (word (secondOldCell 0)) '' planeRoot 9,
    wordHomeomorph (word (secondOldCell 1)) ''
      secondBalancedPointCarrier (Coloured.Kernel.carryVector 27),
    wordHomeomorph (word (secondOldCell 2)) '' planeRoot 5,
    wordHomeomorph (word secondMacroNew0) '' returnOverlap 21 0,
    wordHomeomorph (word secondMacroNew0) '' returnOverlap 21 1,
    wordHomeomorph (word (secondOldCell 5)) '' planeRoot 4,
    wordHomeomorph (word secondMacroNew0) '' returnOverlap 24 0,
    wordHomeomorph (word secondMacroNew0) '' returnOverlap 24 1,
    wordHomeomorph (word (secondOldCell 8)) ''
      secondBalancedPointCarrier (Coloured.Kernel.carryVector 6),
    wordHomeomorph (word secondMacroNew0) '' returnOverlap 31 0,
    (∅ : Set stablePlane),
    wordHomeomorph (word (secondOldCell 11)) '' planeRoot 1
  ]

theorem second_new0_all_old_whole_contacts (k : Fin 12) :
    planeCell secondMacroNew0 ∩ planeCell (secondOldCell k) =
      secondNew0OldModel k := by
  fin_cases k
  · exact second_new0_old0_whole_root
  · exact second_new0_old1_whole_balanced
  · exact second_new0_old2_whole_root
  · exact second_new0_old3_whole_return
  · exact second_new0_old4_whole_return
  · exact second_new0_old5_whole_root
  · exact second_new0_old6_whole_return
  · exact second_new0_old7_whole_return
  · exact second_new0_old8_whole_balanced
  · exact second_new0_old9_whole_return
  · exact second_new0_old10_empty
  · exact second_new0_old11_whole_root

/-- Actual full carriers, in two rows and twelve columns. -/
def secondCrossModel : Fin 2 → Fin 12 → Set stablePlane :=
  ![secondNew0OldModel, secondNew1OldModel]

/-- All twenty-four actual set equalities; no archive contact label is a premise. -/
theorem second_all_old_whole_contacts (i : Fin 2) (k : Fin 12) :
    planeCell (secondNewCell i) ∩ planeCell (secondOldCell k) =
      secondCrossModel i k := by
  fin_cases i
  · exact second_new0_all_old_whole_contacts k
  · exact second_new1_all_old_contacts k

/-- A common complete prefix transports each entire contact, including all aliases. -/
theorem second_all_old_whole_contacts_after_prefix
    (stem : OriginalStopping.Blocks) (i : Fin 2) (k : Fin 12) :
    planeCell (stem ++ secondNewCell i) ∩
      planeCell (stem ++ secondOldCell k) =
        wordHomeomorph (word stem) '' secondCrossModel i k := by
  rw [common_prefix_pair, second_all_old_whole_contacts]

/-- The whole attachment of the listed 61 predecessors is the union of
these actual carriers. This does not assume the 61-list is semantically exhaustive. -/
theorem second_whole61_attachment_eq_contact_atlas :
    secondWhole61Attachment =
      ⋃ i : Fin 2, ⋃ k : Fin 12, secondCrossModel i k := by
  rw [second_whole61attachment_eq_whole12attachment]
  ext x
  change x ∈ secondOldSupport ∩ secondNewSupport ↔
    x ∈ ⋃ i : Fin 2, ⋃ k : Fin 12, secondCrossModel i k
  constructor
  · intro hx
    have ho := hx.1
    have hn := hx.2
    rw [second_old_support_eq_twelve_whole_cells] at ho
    rw [second_new_support_eq_two_whole_cells] at hn
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ho
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hn
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
    rw [← second_all_old_whole_contacts]
    exact ⟨hi, hk⟩
  · intro hx
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    rw [← second_all_old_whole_contacts] at hk
    constructor
    · rw [second_old_support_eq_twelve_whole_cells]
      exact Set.mem_iUnion.mpr ⟨k, hk.2⟩
    · rw [second_new_support_eq_two_whole_cells]
      exact Set.mem_iUnion.mpr ⟨i, hk.1⟩

/-- Every one of the 61 listed old words has empty actual boundary observer. -/
theorem second_predecessor_whole_observer_empty (j : Fin 61) :
    observe 0 eighteenShifts (word (secondPredecessorCell j)) = ∅ := by
  fin_cases j <;> decide

/-- Both new words have empty actual boundary observer. -/
theorem second_new_whole_observer_empty (i : Fin 2) :
    observe 0 eighteenShifts (word (secondNewCell i)) = ∅ := by
  fin_cases i <;> decide

/-- The finite observer is consumed on the complete original infinite-tail cell. -/
theorem whole_planeCell_inside_of_observer_empty (b : OriginalStopping.Blocks)
    (hb : observe 0 eighteenShifts (word b) = ∅) :
    planeCell b ⊆ interior (planeTranslate 0) := by
  rw [planeCell_eq_planeCylinder]
  exact planeCylinder_subset_interior (word b) (word_diagonal b) hb

theorem second_predecessor_whole_cell_inside (j : Fin 61) :
    planeCell (secondPredecessorCell j) ⊆ interior (planeTranslate 0) :=
  whole_planeCell_inside_of_observer_empty _ (second_predecessor_whole_observer_empty j)

theorem second_new_whole_cell_inside (i : Fin 2) :
    planeCell (secondNewCell i) ⊆ interior (planeTranslate 0) :=
  whole_planeCell_inside_of_observer_empty _ (second_new_whole_observer_empty i)

theorem second_whole63_cells_inside (b : OriginalStopping.Blocks)
    (hb : b ∈ secondWholePredecessorWords) :
    planeCell b ⊆ interior (planeTranslate 0) := by
  simp only [secondWholePredecessorWords, Finset.mem_union] at hb
  rcases hb with hb | hb
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact second_predecessor_whole_cell_inside j
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact second_new_whole_cell_inside i

theorem second_whole63_union_inside :
    secondWholePredecessorUnion ⊆ interior (planeTranslate 0) := by
  intro x hx
  obtain ⟨b, hb, hx⟩ := Set.mem_iUnion₂.mp hx
  exact second_whole63_cells_inside b hb hx

theorem second_whole63_union_isCompact : IsCompact secondWholePredecessorUnion :=
  secondWholePredecessorWords.isCompact_biUnion (fun b _ => whole_planeCell_isCompact b)

/-- One positive metric buffer is selected for the ENTIRE finite region,
before any later path, loop, or disk appears. -/
theorem second_whole63_union_positive_buffer :
    ∃ ρ : ℝ, 0 < ρ ∧
      Metric.cthickening ρ secondWholePredecessorUnion ⊆
        interior (planeTranslate 0) :=
  second_whole63_union_isCompact.exists_cthickening_subset_open
    isOpen_interior second_whole63_union_inside

theorem second_whole63_union_exact_card : secondWholePredecessorWords.card = 63 := by
  decide

theorem second_new_support_subset_whole63_union :
    secondSupport ⊆ secondWholePredecessorUnion :=
  second_support_subset_fourteen_cells.trans
    second_cut_union_subset_whole_predecessor_union

theorem second_whole63_open_port_contractible :
    ContractibleSpace ↥(secondOpenPort secondWholePredecessorUnion) :=
  second_open_port_contractible secondWholePredecessorUnion
    second_new_support_subset_whole63_union

theorem second_whole63_open_port_inside :
    secondOpenPort secondWholePredecessorUnion ⊆ interior (planeTranslate 0) := by
  intro x hx
  exact second_whole63_union_inside (interior_subset hx.2)

/-- Exact boundary values and same actual open side for every circle in
this one port. This is not a filling for arbitrary loops in the whole region. -/
theorem second_whole63_open_port_exact_circle_filling
    (f : C(PathDisk.Sphere, stablePlane))
    (hf : range f ⊆ secondOpenPort secondWholePredecessorUnion) :
    ∃ F : C(PathDisk.Disk, stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ secondOpenPort secondWholePredecessorUnion ∧
      range F ⊆ interior (planeTranslate 0) := by
  obtain ⟨F, hboundary, hport⟩ :=
    second_open_port_exact_circle_filling secondWholePredecessorUnion
      second_new_support_subset_whole63_union f hf
  exact ⟨F, hboundary, hport, hport.trans second_whole63_open_port_inside⟩

end RauzyN4.R148ActualSecondMacroCompleteContactAtlas

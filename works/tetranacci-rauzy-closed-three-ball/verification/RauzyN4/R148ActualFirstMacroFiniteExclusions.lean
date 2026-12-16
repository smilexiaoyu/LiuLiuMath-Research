import RauzyN4.R148ActualFirstMacroCompleteContacts

/-! Both newly found singleton contacts are REMOVED by the actual open
TEN-cell stopping-layer union. Each has a complete omitted-cell address
witness; no generic claim that finite contacts are always removed is used. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualFirstMacroFiniteExclusions
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortDecomposition R148ActualMacroPredecessorNormalization
open R148ActualFirstMacroTripleWitness R148ActualFirstMacroOpenRetention
open R148ActualFirstMacroCompleteContacts
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem bank_images_equal (a b : OriginalStopping.Blocks)
    (i j : Coloured.Kernel.WitnessId)
    (h : (3 : ℤ) • wordShift (word a) +
        (integerM^[(word a).length]) (Coloured.Kernel.witnessNum i) =
      (3 : ℤ) • wordShift (word b) +
        (integerM^[(word b).length]) (Coloured.Kernel.witnessNum j)) :
    wordHomeomorph (word a) (kernelPoint i) =
      wordHomeomorph (word b) (kernelPoint j) := by
  apply Subtype.ext
  rw [wordHomeomorph_val,wordHomeomorph_val]
  change RauzyN4.affineWord (word a) (Coloured.Kernel.witnessPoint i) =
    RauzyN4.affineWord (word b) (Coloured.Kernel.witnessPoint j)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint,affineWord_rationalPoint]
  exact congrArg Coloured.Kernel.rationalPoint h

theorem omitted_cell_excludes_point (b : OriginalStopping.Blocks)
    (hb : StopsAt 15 b) (hn : b ∉ firstCutWords) (x : stablePlane)
    (hx : x ∈ planeCell b) : x ∉ firstMacroU0 := by
  intro hU
  have hh := R148ActualStoppingLayerHit.all_hits_selected_of_mem_interior
    15 firstCutWords first_cut_words_subset_stopping_fifteen x hU
  exact hn (hh b ((mem_stoppingWords 15 b).mpr hb) hx)

theorem macroPoint5_omitted_bank :
    macroPoint5 = wordHomeomorph (word firstTieRejectedWord) (kernelPoint 188) :=
  bank_images_equal (firstCutCell 5) firstTieRejectedWord 94 188 (by decide)

theorem macroPoint5_not_mem_U0 : macroPoint5 ∉ firstMacroU0 := by
  apply omitted_cell_excludes_point firstTieRejectedWord
    first_tie_rejected_stopsAt_fifteen first_tie_rejected_word_not_selected
  rw [macroPoint5_omitted_bank]
  exact kernelPoint_image_mem _ _

def macroPoint9RejectedWord : OriginalStopping.Blocks := [0,0,1,1,1,1,2,0,0]

theorem macroPoint9_rejected_stopsAt : StopsAt 15 macroPoint9RejectedWord := by
  refine ⟨by decide,by decide,?_⟩
  intro _
  decide

theorem macroPoint9_rejected_not_selected : macroPoint9RejectedWord ∉ firstCutWords := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  have hn : ∀ i : Fin 10, firstCutCell i ≠ macroPoint9RejectedWord := by decide
  exact hn i hi

theorem macroPoint9_omitted_bank :
    macroPoint9 = wordHomeomorph (word macroPoint9RejectedWord) (kernelPoint 176) :=
  bank_images_equal (firstCutCell 9) macroPoint9RejectedWord 18 176 (by decide)

theorem macroPoint9_not_mem_U0 : macroPoint9 ∉ firstMacroU0 := by
  apply omitted_cell_excludes_point macroPoint9RejectedWord
    macroPoint9_rejected_stopsAt macroPoint9_rejected_not_selected
  rw [macroPoint9_omitted_bank]
  exact kernelPoint_image_mem _ _

theorem new1_old5_open_empty :
    (planeCell firstMacroNew1 ∩ planeCell (firstCutCell 5)) ∩ firstMacroU0 = ∅ := by
  rw [new1_old5_singleton]
  exact disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr macroPoint5_not_mem_U0)

theorem new1_old9_open_empty :
    (planeCell firstMacroNew1 ∩ planeCell (firstCutCell 9)) ∩ firstMacroU0 = ∅ := by
  rw [new1_old9_singleton]
  exact disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr macroPoint9_not_mem_U0)

def finiteMacroTies : Set stablePlane := {firstTiePoint,macroPoint5,macroPoint9}

theorem finiteMacroTies_disjoint_U0 : Disjoint finiteMacroTies firstMacroU0 := by
  apply disjoint_left.mpr
  rintro x (rfl|rfl|rfl) hx
  · exact first_tie_point_not_mem_first_macro_U0 hx
  · exact macroPoint5_not_mem_U0 hx
  · exact macroPoint9_not_mem_U0 hx

end RauzyN4.R148ActualFirstMacroFiniteExclusions

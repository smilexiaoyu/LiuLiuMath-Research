import RauzyN4.R148MacroReturnContactModels

/-! All SIXTEEN full new-to-predecessor contacts in the first literal macro.
The twelve previously unchecked pairs are now all bound to whole original
root images, with the two singleton rows and all empty rows explicit.
No claim that open traces keep closed ties or retain connectivity is made. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualFirstMacroCompleteContacts
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortRootIdentifications
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroTripleWitness
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroFourContacts
open R148FullReturnContactNormalization R148MacroReturnContactModels
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000

theorem new0_old4_empty :
    planeCell firstMacroNew0 ∩ planeCell (firstCutCell 4) = ∅ :=
  equal_prefix_contact_empty firstMacroNew0 (firstCutCell 4)
    [(false,false),(false,false),(true,true),(false,false),(true,true),(false,false),(true,true),(false,false),(true,true),(false,false),(false,false),(false,true),(false,false),(false,false),(true,true),(false,false)]
    (fun _ => rfl) (fun _ => rfl) (by decide)

theorem new0_old5_empty :
    planeCell firstMacroNew0 ∩ planeCell (firstCutCell 5) = ∅ :=
  equal_prefix_contact_empty firstMacroNew0 (firstCutCell 5)
    [(false,false),(false,false),(true,true),(false,false),(true,true),(false,false),(true,true),(false,false),(true,true),(false,false),(false,false),(false,true),(false,false),(false,true),(true,true),(false,false)]
    (fun _ => rfl) (fun _ => rfl) (by decide)

theorem new0_old6_empty :
    planeCell firstMacroNew0 ∩ planeCell (firstCutCell 6) = ∅ :=
  equal_prefix_contact_empty firstMacroNew0 (firstCutCell 6)
    [(false,false),(false,false),(true,true),(false,false),(true,true),(false,false),(true,true),(false,false),(true,true),(false,false),(false,false),(false,true),(false,true),(false,false),(true,true),(false,false)]
    (fun _ => rfl) (fun _ => rfl) (by decide)

theorem new0_old7_root9 :
    planeCell firstMacroNew0 ∩ planeCell (firstCutCell 7) =
      wordHomeomorph (word (firstCutCell 7)) '' (planeBranch 0 '' planeRoot 9) := by
  rw [inter_comm,whole_return_contact (firstCutCell 7) firstMacroNew0 23 0 (by decide) (by decide),
    returnOverlap_zero,mixedOverlap23_eq_plane_root_image]
  rfl

theorem new0_old8_root7 :
    planeCell firstMacroNew0 ∩ planeCell (firstCutCell 8) =
      wordHomeomorph (word (firstCutCell 8)) '' (planeBranch 0 '' planeRoot 7) := by
  rw [inter_comm,whole_return_contact (firstCutCell 8) firstMacroNew0 20 0 (by decide) (by decide),
    mixed20_whole_parent6,parent6_whole_root7]

theorem new0_old9_empty :
    planeCell firstMacroNew0 ∩ planeCell (firstCutCell 9) = ∅ := by
  rw [inter_comm,whole_return_contact (firstCutCell 9) firstMacroNew0 9 0 (by decide) (by decide),
    mixed9_zero_empty,image_empty]

theorem new1_old4_root11 :
    planeCell firstMacroNew1 ∩ planeCell (firstCutCell 4) =
      wordHomeomorph (word (firstCutCell 4)) '' planeRoot 11 := by
  rw [inter_comm,whole_return_contact (firstCutCell 4) firstMacroNew1 34 0 (by decide) (by decide),
    returnOverlap_zero,mixedOverlap34_eq_plane_root11]
  rfl

def macroPoint5 : stablePlane :=
  wordHomeomorph (word (firstCutCell 5)) (R148ActualRecursivePortDecomposition.kernelPoint 94)

theorem new1_old5_singleton :
    planeCell firstMacroNew1 ∩ planeCell (firstCutCell 5) = {macroPoint5} := by
  rw [inter_comm,whole_return_contact (firstCutCell 5) firstMacroNew1 30 0 (by decide) (by decide),
    mixed30_zero_singleton,image_singleton]
  rfl

theorem new1_old6_root10 :
    planeCell firstMacroNew1 ∩ planeCell (firstCutCell 6) =
      wordHomeomorph (word (firstCutCell 6)) '' (planeBranch 0 '' planeRoot 10) := by
  rw [inter_comm,whole_return_contact (firstCutCell 6) firstMacroNew1 25 0 (by decide) (by decide),
    returnOverlap_zero,mixedOverlap25_eq_plane_root_image]
  rfl

theorem new1_old7_two_root_images :
    planeCell firstMacroNew1 ∩ planeCell (firstCutCell 7) =
      wordHomeomorph (word (firstCutCell 7)) ''
        ((planeBranch 0 '' (planeBranch (Coloured.Kernel.carryVector 29) '' planeRoot 10)) ∪
         (planeBranch intE0 '' planeRoot 9)) := by
  rw [inter_comm,whole_return_contact (firstCutCell 7) firstMacroNew1 23 1 (by decide) (by decide),
    mixed23_colour1_whole_two_parents,parent11_whole_root10,parent30_whole_root9]

theorem new1_old8_root9 :
    planeCell firstMacroNew1 ∩ planeCell (firstCutCell 8) =
      wordHomeomorph (word (firstCutCell 8)) ''
        (planeBranch intE0 '' (planeBranch 0 '' planeRoot 9)) := by
  rw [inter_comm,whole_return_contact (firstCutCell 8) firstMacroNew1 20 1 (by decide) (by decide),
    mixed20_colour1_whole_parent19,parent19_whole_root9]

def macroPoint9 : stablePlane :=
  wordHomeomorph (word (firstCutCell 9)) (R148ActualRecursivePortDecomposition.kernelPoint 18)

theorem new1_old9_singleton :
    planeCell firstMacroNew1 ∩ planeCell (firstCutCell 9) = {macroPoint9} := by
  rw [inter_comm,whole_return_contact (firstCutCell 9) firstMacroNew1 9 1 (by decide) (by decide),
    mixed9_one_singleton,image_singleton]
  rfl

/-- The full original models in old-index order 2,...,9. The only two-piece
entry has two complete affine root disks, NOT a selected subset of either. -/
def wholeCrossModel : Fin 2 → Fin 8 → Set stablePlane :=
  ![![wordHomeomorph (word firstMacroOld2) '' planeRoot 4,
      {firstTiePoint}, ∅, ∅, ∅,
      wordHomeomorph (word (firstCutCell 7)) '' (planeBranch 0 '' planeRoot 9),
      wordHomeomorph (word (firstCutCell 8)) '' (planeBranch 0 '' planeRoot 7), ∅],
    ![{firstTiePoint}, wordHomeomorph (word firstMacroOld3) '' planeRoot 2,
      wordHomeomorph (word (firstCutCell 4)) '' planeRoot 11, {macroPoint5},
      wordHomeomorph (word (firstCutCell 6)) '' (planeBranch 0 '' planeRoot 10),
      wordHomeomorph (word (firstCutCell 7)) ''
        ((planeBranch 0 '' (planeBranch (Coloured.Kernel.carryVector 29) '' planeRoot 10)) ∪
         (planeBranch intE0 '' planeRoot 9)),
      wordHomeomorph (word (firstCutCell 8)) ''
        (planeBranch intE0 '' (planeBranch 0 '' planeRoot 9)), {macroPoint9}]]

def newIndex (n : Fin 2) : Fin 10 := ⟨n.val,by omega⟩
def oldIndex (k : Fin 8) : Fin 10 := ⟨k.val+2,by omega⟩

/-- Exhaustive actual whole-set atlas. No contact query is a premise. -/
theorem all_sixteen_whole_contacts (n : Fin 2) (k : Fin 8) :
    planeCell (firstCutCell (newIndex n)) ∩ planeCell (firstCutCell (oldIndex k)) =
      wholeCrossModel n k := by
  fin_cases n <;> fin_cases k
  · exact first_macro_cross_piece_whole_root4
  · exact first_new0_old3_whole_singleton
  · exact new0_old4_empty
  · exact new0_old5_empty
  · exact new0_old6_empty
  · exact new0_old7_root9
  · exact new0_old8_root7
  · exact new0_old9_empty
  · exact first_tie_second_cross_piece_whole_singleton
  · exact first_new1_old3_whole_root2
  · exact new1_old4_root11
  · exact new1_old5_singleton
  · exact new1_old6_root10
  · exact new1_old7_two_root_images
  · exact new1_old8_root9
  · exact new1_old9_singleton

/-- Arbitrary complete stems, with the SAME word map for the entire pair. -/
theorem all_sixteen_prefixed_contacts (stem : OriginalStopping.Blocks)
    (n : Fin 2) (k : Fin 8) :
    planeCell (stem ++ firstCutCell (newIndex n)) ∩
      planeCell (stem ++ firstCutCell (oldIndex k)) =
        wordHomeomorph (word stem) '' wholeCrossModel n k := by
  rw [common_prefix_pair,all_sixteen_whole_contacts]

/-- Openness is imposed only AFTER the complete carriers are classified. -/
theorem all_sixteen_open_cuts (n : Fin 2) (k : Fin 8) :
    (planeCell (firstCutCell (newIndex n)) ∩ planeCell (firstCutCell (oldIndex k))) ∩ firstMacroU0 =
      wholeCrossModel n k ∩ firstMacroU0 := by
  rw [all_sixteen_whole_contacts]

end RauzyN4.R148ActualFirstMacroCompleteContacts

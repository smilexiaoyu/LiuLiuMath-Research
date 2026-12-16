import RauzyN4.R148ActualThreeTraceCollapse

/-! Complete remaining core interface for index 2. The possible extra
index1/index2 tie is retained by actual membership in the whole grouped
root, not discarded and not replaced by a chosen spanning edge. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualIndexTwoInterface
open OriginalStopping AffineCylinderInteriors R148ActualRecursivePortDecomposition
open R148ActualRecursivePortRootIdentifications R148ActualRecursiveOpenDiskPorts
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroOpenRetention
open R148FullReturnContactNormalization R148ReturnColourSaturation
open R148ActualFirstMacroFourContacts R148ActualFirstMacroCompleteContacts
open R148ActualFirstMacroNineDiskTraces R148ActualNineDiskFrames
open R148ActualFirstTraceInterface R148ActualTerminalTraceInterface
open R148ActualFourthTraceSeparation R148ActualSeventhCellRegrouping
open R148ActualFirstMacroFiniteExclusions R148ActualFiveTraceBridges
open R148ActualFifthTraceInterface R148ActualThreeTraceCollapse
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

theorem root10_zero_return_whole : returnOverlap 32 0 = planeRoot 10 := by
  symm
  calc
    planeRoot 10 = ⋃ j ∈ ({0} : Finset Coloured.Colour), rootColourPiece 10 j :=
      whole_root_selected_colours 10 {0} (all_excluded_colours.2 2)
    _ = rootColourPiece 10 0 := by simp
    _ = returnOverlap 32 0 := rootColourPiece_eq_returnOverlap 10 32 (by decide) 0

theorem old7_old4_complete_root10 :
    planeCell (firstCutCell 7) ∩ planeCell (firstCutCell 4) =
      groupFrame '' planeRoot 10 := by
  rw [whole_return_contact (firstCutCell 7) (firstCutCell 4) 32 0 (by decide) (by decide),
    root10_zero_return_whole]
  rfl

def indexTwoArc : Set stablePlane := groupFrame '' (Subtype.val ⁻¹' perimeterPiece 7 2)
def indexTwoArcTrace : Set stablePlane := indexTwoArc ∩ firstMacroU0

theorem index_two_group_entire_closed_joint :
    diskPiece 2 ∩ groupClosed = indexTwoArc := by
  have h2 : diskPiece 2 = planeCell firstMacroNew1 ∩ planeCell (firstCutCell 4) :=
    ((all_sixteen_whole_contacts 1 2).trans (whole_models_as_disks 1 2)).symm
  have he : diskPiece 2 ∩ groupClosed =
      groupClosed ∩ (planeCell (firstCutCell 7) ∩ planeCell (firstCutCell 4)) := by
    ext x
    constructor
    · intro h
      exact ⟨h.2,(seventh_old_closed_attachment_eq_group.symm.subset h.2).2,(h2.subset h.1).2⟩
    · intro h
      have hn := (seventh_old_closed_attachment_eq_group.symm.subset h.1).1
      have hnew : x ∈ planeCell firstMacroNew1 := hn.resolve_left
        (fun h0 => (new0_old4_empty.subset ⟨h0,h.2.2⟩).elim)
      exact ⟨h2.symm.subset ⟨hnew,h.2.2⟩,h.1⟩
  rw [he,old7_old4_complete_root10,groupClosed_eq_whole_root7_image,
    ←image_inter groupFrame.injective]
  apply congrArg (fun S : Set stablePlane => groupFrame '' S)
  ext x
  have hf : rootArcFamily (perimeterArc 7 2) = ({7,10} : Finset (Fin 12)) := by decide
  change ((x:R4) ∈ rootContact 7 ∧ (x:R4) ∈ rootContact 10) ↔
    (x:R4) ∈ rootJointSet (rootArcFamily (perimeterArc 7 2))
  rw [hf,rootJoint_pair_mem]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩⟩

def coreTie : stablePlane := wordHomeomorph (frameWord 2) (kernelPoint 125)

private theorem periodic_eq_bank (a : Mask) (k : Coloured.Kernel.WitnessId)
    (hn : periodNumerator a = Coloured.Kernel.witnessNum k) :
    periodicPoint a = (kernelPoint k:R4) := by
  rw [periodicPoint_as_thirdPoint,hn]
  change thirdPoint _ = Coloured.Kernel.rationalPoint _
  unfold thirdPoint Coloured.Kernel.rationalPoint
  norm_num [Coloured.Kernel.witnessDenominator]

theorem index_one_two_joint_subset_tie : diskPiece 1 ∩ diskPiece 2 ⊆ {coreTie} := by
  rintro x ⟨h1,h2⟩
  obtain ⟨a,ha,he⟩ := one_step_overlap (frameWord 2) (frameWord 1) ![1,1,-1,-1]
    (by decide) (by decide) (by decide)
    (diskPiece_in_frame_tile 2 h2) (diskPiece_in_frame_tile 1 h1)
  rw [balanced_contact_eq_singleton (by decide : (![1,1,-1,-1] : Z4) ∈ sixBalanced)] at ha
  have hb : balancedPoint ![1,1,-1,-1] = (kernelPoint 125:R4) :=
    periodic_eq_bank _ _ (by decide)
  have ha' : a = kernelPoint 125 := Subtype.ext ((mem_singleton_iff.mp ha).trans hb)
  exact he.symm.trans (congrArg (wordHomeomorph (frameWord 2)) ha')

/-- This full tie is absorbed only after actual membership is proved. -/
theorem coreTie_mem_groupClosed : coreTie ∈ groupClosed := by
  have he : coreTie = groupFrame (kernelPoint 125) :=
    bank_images_equal (firstCutCell 4) (firstCutCell 7) 125 125 (by decide)
  have hp : kernelPoint 125 ∈ planeRoot 7 := by
    have hb : periodicPoint (![true,true,false,false] : Mask) = (kernelPoint 125:R4) :=
      periodic_eq_bank _ _ (by decide)
    refine ⟨kernelPoint_mem_original_tile 125,?_⟩
    change (kernelPoint 125:R4) ∈ translatedTile (rootAt 7)
    rw [←hb]
    exact (periodicPoint_tile_iff (by decide) (rootAt_a3 7)).mpr (by decide)
  rw [he,groupClosed_eq_whole_root7_image]
  exact ⟨kernelPoint 125,hp,rfl⟩

def afterFourTraces : Set stablePlane := diskTrace 1 ∪ (groupTrace ∪ diskTrace 4)

theorem post_three_cover : afterThreeTraces = diskTrace 2 ∪ afterFourTraces := by
  rw [afterThree_exact_four_piece_union]
  exact union_left_comm (diskTrace 1) (diskTrace 2) (groupTrace ∪ diskTrace 4)

theorem index_two_entire_attachment :
    diskTrace 2 ∩ afterFourTraces = diskTrace 2 ∩ groupTrace := by
  apply Subset.antisymm
  · rintro x ⟨h2,h1|hG|h4⟩
    · have he : x = coreTie := index_one_two_joint_subset_tie ⟨h1.1,h2.1⟩
      exact ⟨h2,he.symm ▸ coreTie_mem_groupClosed,h2.2⟩
    · exact ⟨h2,hG⟩
    · exact (disjoint_left.mp (fourth_trace_disjoint_all_other_traces 2 (by decide)) h4 h2).elim
  · rintro x ⟨h2,hG⟩
    exact ⟨h2,Or.inr (Or.inl hG)⟩

theorem entire_index_two_interface : diskTrace 2 ∩ afterFourTraces = indexTwoArcTrace := by
  rw [index_two_entire_attachment]
  have hc (K L U : Set stablePlane) : (K ∩ U) ∩ (L ∩ U) = (K ∩ L) ∩ U := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,
      fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩
  exact (hc (diskPiece 2) groupClosed firstMacroU0).trans
    (congrArg (fun K : Set stablePlane => K ∩ firstMacroU0) index_two_group_entire_closed_joint)

end RauzyN4.R148ActualIndexTwoInterface

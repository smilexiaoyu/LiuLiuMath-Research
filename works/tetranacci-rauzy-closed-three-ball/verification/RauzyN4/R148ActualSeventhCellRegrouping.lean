import RauzyN4.R148ReturnColourSaturation

/-! An actual, complete regrouping of disk indices 3,6,7. They are not
merely individually contractible: their entire CLOSED union equals one
larger affine original root7. Every point of that root's intrinsic open
disk has a proved ambient neighborhood in the SAME ten-cell union. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualSeventhCellRegrouping
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortRootIdentifications R148ActualRecursiveOpenDiskPorts
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroOpenRetention
open R148FullReturnContactNormalization R148MacroReturnContactModels
open R148ActualFirstMacroCompleteContacts R148ActualFirstMacroNineDiskTraces
open R148ActualNineDiskFrames R148ReturnColourSaturation
open R148RootBoundaryPunctureHomology R148ActualRecursiveOpenPortPieceContractions
open R148DiskTraceContractions
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Actual all-tail rejection, quantified over every first colour. -/
theorem root7_excluded_returns :
    ∀ a b : Coloured.Colour, b ∉ ({0,1} : Finset Coloured.Colour) →
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId 7 a b) := by decide

/-- Three whole coloured parents exhaust the whole original root. -/
theorem root7_complete_three_parent_union :
    planeRoot 7 = planeParent 10 ∪ (planeParent 11 ∪ planeParent 30) := by
  rw [whole_root_selected_colours 7 {0,1} root7_excluded_returns]
  have he : (⋃ j ∈ ({0,1} : Finset Coloured.Colour), rootColourPiece 7 j) =
      rootColourPiece 7 0 ∪ rootColourPiece 7 1 := by simp
  rw [he,rootColourPiece_eq_returnOverlap 7 23 (by decide) 0,
    rootColourPiece_eq_returnOverlap 7 23 (by decide) 1,
    returnOverlap_zero,mixedOverlap23_eq_parent10,mixed23_colour1_whole_two_parents]

def groupFrame : stablePlane ≃ₜ stablePlane := wordHomeomorph (word (firstCutCell 7))
def groupClosed : Set stablePlane := diskPiece 3 ∪ (diskPiece 6 ∪ diskPiece 7)
def groupTrace : Set stablePlane := groupClosed ∩ firstMacroU0

/-- No smaller carrier, omitted rim, or replacement root is introduced. -/
theorem groupClosed_eq_whole_root7_image :
    groupClosed = groupFrame '' planeRoot 7 := by
  have h3 : groupFrame '' planeParent 10 = diskPiece 3 := by
    rw [←mixedOverlap23_eq_parent10,mixedOverlap23_eq_plane_root_image,image_image]
    change (fun z => groupFrame (planeBranch 0 z)) '' planeRoot 9 =
      (fun z => groupFrame (branchFrame 0 z)) '' planeRoot 9
    simp only [branchFrame_apply]
  have h6 : groupFrame '' planeParent 11 = diskPiece 6 := by
    rw [parent11_whole_root10,image_image,image_image]
    change (fun z => groupFrame (planeBranch 0 (planeBranch (Coloured.Kernel.carryVector 29) z))) ''
      planeRoot 10 =
      (fun z => groupFrame (branchFrame 0 (branchFrame (Coloured.Kernel.carryVector 29) z))) ''
        planeRoot 10
    simp only [branchFrame_apply]
  have h7 : groupFrame '' planeParent 30 = diskPiece 7 := by
    rw [parent30_whole_root9,image_image]
    change (fun z => groupFrame (planeBranch intE0 z)) '' planeRoot 9 =
      (fun z => groupFrame (branchFrame intE0 z)) '' planeRoot 9
    simp only [branchFrame_apply]
  rw [root7_complete_three_parent_union,image_union,image_union,h3,h6,h7]
  rfl

theorem groupTrace_eq_three_traces :
    groupTrace = diskTrace 3 ∪ (diskTrace 6 ∪ diskTrace 7) := by
  unfold groupTrace groupClosed diskTrace
  rw [union_inter_distrib_right,union_inter_distrib_right]

theorem seventh_old_closed_attachment_eq_group :
    ((planeCell firstMacroNew0 ∪ planeCell firstMacroNew1) ∩ planeCell (firstCutCell 7)) =
      groupClosed := by
  rw [union_inter_distrib_right]
  have h0 := (all_sixteen_whole_contacts 0 5).trans (whole_models_as_disks 0 5)
  have h1 := (all_sixteen_whole_contacts 1 5).trans (whole_models_as_disks 1 5)
  change planeCell firstMacroNew0 ∩ planeCell (firstCutCell 7) = diskPiece 3 at h0
  change planeCell firstMacroNew1 ∩ planeCell (firstCutCell 7) = diskPiece 6 ∪ diskPiece 7 at h1
  rw [h0,h1]
  rfl

theorem seventh_old_open_attachment_eq_group :
    (((planeCell firstMacroNew0 ∪ planeCell firstMacroNew1) ∩ planeCell (firstCutCell 7)) ∩
      firstMacroU0) = groupTrace := by rw [seventh_old_closed_attachment_eq_group]; rfl

theorem return0_frame (z : stablePlane) :
    wordHomeomorph (word firstMacroNew0) z = groupFrame (returnFrame (rootAt 7) 0 z) :=
  word_return_frame (word (firstCutCell 7)) (word firstMacroNew0) (rootAt 7) 0
    (by decide) (by decide) z

theorem return1_frame (z : stablePlane) :
    wordHomeomorph (word firstMacroNew1) z = groupFrame (returnFrame (rootAt 7) 1 z) :=
  word_return_frame (word (firstCutCell 7)) (word firstMacroNew1) (rootAt 7) 1
    (by decide) (by decide) z

/-- Both complete retained return-colour tiles, not just contact points. -/
theorem retainedPair_whole_image_subset :
    groupFrame '' retainedPair 7 {0,1} ⊆ firstCutUnion := by
  rintro x ⟨y,hy,rfl⟩
  rcases hy with h0 | ⟨j,hj,hc⟩
  · exact selected_cell_subset 7 ((planeCell_eq_homeomorph_image _).symm.subset ⟨y,h0,rfl⟩)
  · have hz : y ∈ returnFrame (rootAt 7) j '' planeTranslate 0 := by
      rw [returnFrame_tile]
      change (y : R4) - proj (rootAt 7) ∈ Coloured.tile j
      rwa [proj_on_a3 (rootAt_a3 7)]
    obtain ⟨z,hz,rfl⟩ := hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [←return0_frame]
      exact selected_cell_subset 0 ((planeCell_eq_homeomorph_image _).symm.subset ⟨z,hz,rfl⟩)
    · rw [←return1_frame]
      exact selected_cell_subset 1 ((planeCell_eq_homeomorph_image _).symm.subset ⟨z,hz,rfl⟩)

theorem whole_group_intrinsic_interior_retained (x : rootContact 7)
    (hx : x ∈ rootIntrinsicInterior 7) :
    groupFrame (rootPointPlane 7 x) ∈ firstMacroU0 := by
  have hi : groupFrame (rootPointPlane 7 x) ∈
      groupFrame '' interior (retainedPair 7 {0,1}) :=
    ⟨_,intrinsic_root_retainedPair_interior 7 {0,1} root7_excluded_returns x hx,rfl⟩
  rw [groupFrame.image_interior] at hi
  exact interior_mono retainedPair_whole_image_subset hi

def wholeGroupDiskMap : ↥ModelDisk ≃ₜ ↥groupClosed :=
  ((boundaryFixedModel 7).homeomorph.symm.trans (rootPlaneHomeomorph 7)).trans
    ((groupFrame.image (planeRoot 7)).trans
      (Homeomorph.setCongr groupClosed_eq_whole_root7_image.symm))

theorem wholeGroupDiskMap_value (u : ↥ModelDisk) :
    (wholeGroupDiskMap u : stablePlane) =
      groupFrame (rootPointPlane 7 ((boundaryFixedModel 7).homeomorph.symm u)) := rfl

/-- Proved for the WHOLE grouped disk, not obtained by gluing nine contractions. -/
theorem whole_group_model_open_disk_retained :
    modelOpenDisk ⊆ traceDomain wholeGroupDiskMap firstMacroU0 := by
  intro u hu
  change (wholeGroupDiskMap u : stablePlane) ∈ firstMacroU0
  rw [wholeGroupDiskMap_value]
  apply whole_group_intrinsic_interior_retained
  change (rootBoundaryFaceHomeomorph 7 ((boundaryFixedModel 7).homeomorph.symm u) :
    BoundarySpace) ∈ interior (boundaryFace 7)
  apply (boundaryFixedModel_mem_ball_iff 7 _).mp
  have hu' : (u : ModelPlane) ∈ Metric.ball (0 : ModelPlane) 1 := hu
  simpa only [Homeomorph.apply_symm_apply] using hu'

/-- Full trace coordinates include every retained point of the grouped rim. -/
def wholeGroupTraceMap :
    ↥(traceDomain wholeGroupDiskMap firstMacroU0) ≃ₜ ↥groupTrace :=
  traceHomeomorph wholeGroupDiskMap firstMacroU0

theorem wholeGroupTraceMap_value (u : ↥(traceDomain wholeGroupDiskMap firstMacroU0)) :
    (wholeGroupTraceMap u : stablePlane) = (wholeGroupDiskMap (u : ↥ModelDisk) : stablePlane) := rfl

end RauzyN4.R148ActualSeventhCellRegrouping

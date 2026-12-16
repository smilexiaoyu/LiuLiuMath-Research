import RauzyN4.R148ActualNineTraceContractions

/-! The remaining meeting of the fourth (zero-based) actual disk with
trace eight is a WHOLE singleton. A different omitted complete stopping
cell excludes that same point from the unchanged ten-cell open region.
Neither a bank sample nor pairwise nonemptiness stands for a full joint. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualFourthTraceTie
open OriginalStopping AffineCylinderInteriors Coloured.Common
open R148ActualRecursivePortDecomposition R148ActualRecursivePortRootIdentifications
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroOpenRetention
open R148MacroReturnContactModels R148ActualFirstMacroCompleteContacts
open R148ActualFirstMacroNineDiskTraces R148ActualNineDiskFrames
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem piece4_whole_contact :
    planeCell firstMacroNew0 ∩ planeCell (firstCutCell 8) = diskPiece 4 :=
  (all_sixteen_whole_contacts 0 6).trans (whole_models_as_disks 0 6)

theorem piece8_whole_contact :
    planeCell firstMacroNew1 ∩ planeCell (firstCutCell 8) = diskPiece 8 :=
  (all_sixteen_whole_contacts 1 6).trans (whole_models_as_disks 1 6)

/-- Both complete coloured parents, with all four actual placements. -/
theorem parent6_inter_parent19 :
    planeParent 6 ∩ planeParent 19 = {kernelPoint 38} := by
  have he : planeParent 6 ∩ planeParent 19 =
      (Subtype.val ⁻¹' contact 220 : Set stablePlane) := by
    have h6 : Data.config (OccurrenceData.parentId 6) =
        [(0,0),(0,Coloured.Kernel.carryVector 20)] := by decide
    have h19 : Data.config (OccurrenceData.parentId 19) =
        [(1,0),(1,Coloured.Kernel.carryVector 20)] := by decide
    have h220 : Data.config 220 =
        [(0,0),(1,0),(0,Coloured.Kernel.carryVector 20),(1,Coloured.Kernel.carryVector 20)] := by decide
    ext x
    change ((x:R4) ∈ realize (Data.config (OccurrenceData.parentId 6)) ∧
      (x:R4) ∈ realize (Data.config (OccurrenceData.parentId 19))) ↔
      (x:R4) ∈ realize (Data.config 220)
    rw [h6,h19,h220]
    simp only [realize,Set.mem_setOf_eq,List.forall_mem_cons,List.forall_mem_nil,
      and_true,proj_zero,sub_zero]
    tauto
  rw [he,contact_singleton (s := 220) (by decide)]
  have hpoint : contactPoint 220 = (kernelPoint 38 : R4) := by
    exact congrArg Coloured.Kernel.rationalPoint (by decide)
  rw [hpoint]
  ext x
  exact ⟨fun hx => mem_singleton_iff.mpr (Subtype.ext hx),
    fun hx => congrArg Subtype.val (mem_singleton_iff.mp hx)⟩

def fourthTiePoint : stablePlane :=
  wordHomeomorph (word (firstCutCell 8)) (kernelPoint 38)

theorem piece4_inter_piece8_whole_singleton :
    diskPiece 4 ∩ diskPiece 8 = {fourthTiePoint} := by
  rw [←piece4_whole_contact,←piece8_whole_contact,
    new0_old8_root7,new1_old8_root9,←parent6_whole_root7,←parent19_whole_root9,
    ←Set.image_inter (wordHomeomorph (word (firstCutCell 8))).injective,
    parent6_inter_parent19,image_singleton]
  rfl

/-- This is a complete eighteen-bit cell in the very same StopsAt 15 layer. -/
def fourthRejectedWord : OriginalStopping.Blocks := firstMacroPrefix ++ [3]

theorem fourth_rejected_stopsAt : StopsAt 15 fourthRejectedWord := by
  refine ⟨by decide,by decide,?_⟩
  intro _
  decide

theorem fourth_rejected_not_selected : fourthRejectedWord ∉ firstCutWords := by
  intro hh
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh
  exact (show ∀ i : Fin 10, firstCutCell i ≠ fourthRejectedWord from by decide) i hi

theorem fourth_tie_rejected_whole_value :
    fourthTiePoint = wordHomeomorph (word fourthRejectedWord) (kernelPoint 91) := by
  apply Subtype.ext
  change RauzyN4.affineWord (word (firstCutCell 8)) (Coloured.Kernel.witnessPoint 38) =
    RauzyN4.affineWord (word fourthRejectedWord) (Coloured.Kernel.witnessPoint 91)
  unfold Coloured.Kernel.witnessPoint
  rw [affineWord_rationalPoint,affineWord_rationalPoint]
  exact congrArg Coloured.Kernel.rationalPoint (by decide)

theorem fourth_tie_in_omitted_whole_cell :
    fourthTiePoint ∈ planeCell fourthRejectedWord := by
  rw [fourth_tie_rejected_whole_value]
  exact kernelPoint_image_mem fourthRejectedWord 91

theorem fourth_tie_not_mem_same_U0 : fourthTiePoint ∉ firstMacroU0 := by
  intro hu
  exact fourth_rejected_not_selected
    (R148ActualStoppingLayerHit.all_hits_selected_of_mem_interior
      15 firstCutWords first_cut_words_subset_stopping_fifteen fourthTiePoint hu
      fourthRejectedWord ((mem_stoppingWords 15 _).mpr fourth_rejected_stopsAt)
      fourth_tie_in_omitted_whole_cell)

theorem trace4_inter_trace8_empty : diskTrace 4 ∩ diskTrace 8 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨h4,hu⟩,h8,_⟩
  have hx := piece4_inter_piece8_whole_singleton.subset ⟨h4,h8⟩
  exact fourth_tie_not_mem_same_U0 (mem_singleton_iff.mp hx ▸ hu)

end RauzyN4.R148ActualFourthTraceTie

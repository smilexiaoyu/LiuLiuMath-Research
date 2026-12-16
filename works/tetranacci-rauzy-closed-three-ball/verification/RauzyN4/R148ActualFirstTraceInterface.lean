import RauzyN4.R148ActualTwoFullAttachmentComponents

/-! The entire first trace attaches to all other traces along one original
perimeter arc, cut by the unchanged U0. All other original contacts are
accounted for. This is a whole-set statement, not a chosen bridge. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualFirstTraceInterface
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortRootIdentifications R148ActualRecursivePortAffine
open R148ActualMacroPredecessorNormalization R148FullReturnContactNormalization
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroFourContacts
open R148ActualFirstMacroCompleteContacts R148ActualFirstMacroNineDiskTraces
open R148ActualFourthTraceSeparation R148ActualSeventhCellRegrouping
open R148ActualFiveTraceBridges R148ActualRecursiveOpenDiskPorts
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem latticeVec_neg_local (q : Z4) : latticeVec (-q) = -latticeVec q := by
  ext i
  simp [latticeVec]

theorem opposite_root_translation (r s : Fin 12) (hn : rootAt s = -rootAt r) :
    planeLatticeShift (rootAt r) '' planeRoot s = planeRoot r := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (proj (rootAt r)+(y:R4)) ∈ originalTile ∧
      (proj (rootAt r)+(y:R4))-latticeVec (rootAt r) ∈ originalTile
    constructor
    · have h := hy.2
      change (y:R4)-latticeVec (rootAt s) ∈ originalTile at h
      simpa only [hn,latticeVec_neg_local,sub_neg_eq_add,proj_on_a3 (rootAt_a3 r),add_comm] using h
    · simpa only [proj_on_a3 (rootAt_a3 r),add_sub_cancel_left] using hy.1
  · intro hx
    let y : stablePlane := ⟨(x:R4)-proj (rootAt r),stable_difference x.property (total_P _)⟩
    refine ⟨y,?_,?_⟩
    · change (x:R4)-proj (rootAt r) ∈ originalTile ∧
        ((x:R4)-proj (rootAt r))-latticeVec (rootAt s) ∈ originalTile
      constructor
      · have h := hx.2
        change (x:R4)-latticeVec (rootAt r) ∈ originalTile at h
        simpa only [proj_on_a3 (rootAt_a3 r)] using h
      · simpa only [hn,latticeVec_neg_local,sub_neg_eq_add,proj_on_a3 (rootAt_a3 r),sub_add_cancel] using hx.1
    · apply Subtype.ext
      change proj (rootAt r)+((x:R4)-proj (rootAt r)) = (x:R4)
      abel

theorem old2_old7_complete_arc_host :
    planeCell firstMacroOld2 ∩ planeCell (firstCutCell 7) =
      wordHomeomorph (word firstMacroOld2) '' planeRoot 1 := by
  rw [inter_comm,whole_return_contact (firstCutCell 7) firstMacroOld2 25 0
    (by decide) (by decide),returnOverlap_zero,mixedOverlap25_eq_plane_root_image,image_image]
  let w : PairWord := word (firstCutCell 7) ++ [(false,false)]
  have he (z : stablePlane) :
      wordHomeomorph (word (firstCutCell 7)) (planeBranch 0 z) =
        wordHomeomorph (word firstMacroOld2) (planeLatticeShift (rootAt 1) z) :=
    (wordHomeomorph_comp_planeBranch _ w 0 (by decide) (by decide) z).symm.trans
      (wordHomeomorph_comp_planeLatticeShift _ w (rootAt 1) (by decide) (by decide) z)
  calc
    _ = (fun z => wordHomeomorph (word firstMacroOld2) (planeLatticeShift (rootAt 1) z)) '' planeRoot 10 :=
      image_congr (fun z _ => he z)
    _ = wordHomeomorph (word firstMacroOld2) '' (planeLatticeShift (rootAt 1) '' planeRoot 10) :=
      (image_image _ _ _).symm
    _ = _ := by rw [opposite_root_translation 1 10 (by decide)]

def firstArc : Set stablePlane :=
  wordHomeomorph (word firstMacroOld2) '' (Subtype.val ⁻¹' perimeterPiece 4 0)
def firstArcTrace : Set stablePlane := firstArc ∩ firstMacroU0

theorem first_piece_group_complete_arc : diskPiece 0 ∩ groupClosed = firstArc := by
  have h0 : diskPiece 0 = planeCell firstMacroNew0 ∩ planeCell firstMacroOld2 :=
    first_macro_cross_piece_whole_root4.symm
  have he : diskPiece 0 ∩ groupClosed =
      diskPiece 0 ∩ (planeCell firstMacroOld2 ∩ planeCell (firstCutCell 7)) := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1,(h0.subset hx.1).2,(seventh_old_closed_attachment_eq_group.symm.subset hx.2).2⟩
    · intro hx
      exact ⟨hx.1,seventh_old_closed_attachment_eq_group.subset ⟨Or.inl (h0.subset hx.1).1,hx.2.2⟩⟩
  rw [he,old2_old7_complete_arc_host]
  change (wordHomeomorph (word firstMacroOld2) '' planeRoot 4) ∩
      (wordHomeomorph (word firstMacroOld2) '' planeRoot 1) = firstArc
  rw [←image_inter (wordHomeomorph (word firstMacroOld2)).injective]
  apply congrArg (fun S : Set stablePlane => wordHomeomorph (word firstMacroOld2) '' S)
  ext x
  have hf : rootArcFamily (perimeterArc 4 0) = ({4,1} : Finset (Fin 12)) := by decide
  change ((x:R4) ∈ rootContact 4 ∧ (x:R4) ∈ rootContact 1) ↔
      (x:R4) ∈ rootJointSet (rootArcFamily (perimeterArc 4 0))
  rw [hf,rootJoint_pair_mem]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩⟩

theorem first_trace_group_exact : diskTrace 0 ∩ groupTrace = firstArcTrace := by
  have he : (diskPiece 0 ∩ firstMacroU0) ∩ (groupClosed ∩ firstMacroU0) =
      (diskPiece 0 ∩ groupClosed) ∩ firstMacroU0 := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩
  change (diskPiece 0 ∩ firstMacroU0) ∩ (groupClosed ∩ firstMacroU0) = _
  rw [he,first_piece_group_complete_arc]
  rfl

def afterFirstTrace : Set stablePlane := ⋃ i : Fin 9, ⋃ (_ : i ≠ 0), diskTrace i

theorem group_subset_afterFirst : groupTrace ⊆ afterFirstTrace := by
  rw [groupTrace_eq_three_traces]
  intro x hx
  rcases hx with h | h | h
  · exact mem_iUnion₂.mpr ⟨3,by decide,h⟩
  · exact mem_iUnion₂.mpr ⟨6,by decide,h⟩
  · exact mem_iUnion₂.mpr ⟨7,by decide,h⟩

/-- ALL eight other original traces, not merely the selected spanning edge. -/
theorem first_trace_entire_attachment : diskTrace 0 ∩ afterFirstTrace = firstArcTrace := by
  rw [←first_trace_group_exact]
  apply Subset.antisymm
  · rintro x ⟨h0,hh⟩
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hh
    refine ⟨h0,?_⟩
    have hN := (piece_in_whole_contact 0 h0.1).1
    have hO := (piece_in_whole_contact i hx.1).2
    fin_cases i
    · exact (hi rfl).elim
    · have ht : x = R148ActualFirstMacroTripleWitness.firstTiePoint :=
        first_new0_old3_whole_singleton.subset ⟨hN,hO⟩
      exact (first_tie_point_not_mem_first_macro_U0 (ht ▸ h0.2)).elim
    · exact (new0_old4_empty.subset ⟨hN,hO⟩).elim
    · exact R148ActualRegroupedTraceContraction.member_trace_subset_group 3 (by decide) hx
    · exact (disjoint_left.mp (fourth_trace_disjoint_all_other_traces 0 (by decide)) hx h0).elim
    · exact (new0_old6_empty.subset ⟨hN,hO⟩).elim
    · exact R148ActualRegroupedTraceContraction.member_trace_subset_group 6 (by decide) hx
    · exact R148ActualRegroupedTraceContraction.member_trace_subset_group 7 (by decide) hx
    · have h4 : x ∈ diskPiece 4 :=
        ((all_sixteen_whole_contacts 0 6).trans (whole_models_as_disks 0 6)).subset ⟨hN,hO⟩
      exact (disjoint_left.mp piece4_disjoint_piece0 h4 h0.1).elim
  · exact inter_subset_inter_right _ group_subset_afterFirst

end RauzyN4.R148ActualFirstTraceInterface

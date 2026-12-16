import RauzyN4.R148ActualTwoTraceCollapse

/-! The literal trace5 meets the WHOLE post-EF remainder only in trace2.
The three pieces of groupTrace are excluded individually as whole carriers.
No chosen spanning tree or omitted seam supplies this conclusion. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualFifthTraceInterface
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortRootIdentifications R148ActualRecursiveOpenDiskPorts
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroOpenRetention
open R148ActualFirstMacroFourContacts R148ActualFirstMacroCompleteContacts
open R148ActualFirstMacroNineDiskTraces R148ActualNineDiskFrames
open R148ActualFourthTraceSeparation R148ActualFullAttachmentDisconnected
open R148ActualFirstTraceInterface R148ActualTerminalTraceInterface
open R148ActualSeventhCellRegrouping R148ActualTwoTraceCollapse
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

theorem fifth_disjoint_one : Disjoint (diskPiece 5) (diskPiece 1) :=
  ((equal_scale_images_disjoint (frameWord 1) (frameWord 5) ![-2,1,1,0]
    (by decide) (by decide) (by decide) (by decide) (by decide)).mono
      (diskPiece_in_frame_tile 1) (diskPiece_in_frame_tile 5)).symm

theorem fifth_disjoint_seven : Disjoint (diskPiece 5) (diskPiece 7) :=
  ((one_step_images_disjoint (frameWord 7) (frameWord 5) ![1,-2,0,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)).mono
      (diskPiece_in_frame_tile 7) (diskPiece_in_frame_tile 5)).symm

theorem fifth_in_new_frame : diskPiece 5 = newFrame '' planeRoot 1 := by
  have he (z : stablePlane) : diskFrame 5 z = newFrame (planeLatticeShift (rootAt 1) z) := by
    rw [diskFrame_eq_word]
    exact wordHomeomorph_comp_planeLatticeShift _ _ (rootAt 1) (by decide) (by decide) z
  change diskFrame 5 '' planeRoot 10 = _
  rw [image_congr (fun z _ => he z), ←image_image, opposite_root_translation 1 10 (by decide)]

theorem fifth_disjoint_six : Disjoint (diskPiece 5) (diskPiece 6) := by
  rw [fifth_in_new_frame,sixth_in_new_frame]
  apply (disjoint_image_iff newFrame.injective).mpr
  apply disjoint_left.mpr
  intro x h1 h10
  have hn : (rootJointSet ({1,10} : Finset (Fin 12))).Nonempty :=
    ⟨(x:R4),(rootJoint_pair_mem _ _ _).mpr ⟨h1.1,h1.2,h10.2⟩⟩
  exact (by decide : ({1,10} : Finset (Fin 12)) ∉ allowedRootFamilies)
    ((root_joint_nonempty_iff (by simp)).mp hn)

theorem fifth_disjoint_three : Disjoint (diskPiece 5) (diskPiece 3) := by
  apply disjoint_left.mpr
  intro x h5 h3
  exact (new0_old6_empty.subset
    ⟨(piece_in_whole_contact 3 h3).1,(piece_in_whole_contact 5 h5).2⟩).elim

theorem fifth_disjoint_group : Disjoint (diskPiece 5) groupClosed := by
  apply disjoint_left.mpr
  intro x h5 hG
  rcases hG with h3 | h6 | h7
  · exact disjoint_left.mp fifth_disjoint_three h5 h3
  · exact disjoint_left.mp fifth_disjoint_six h5 h6
  · exact disjoint_left.mp fifth_disjoint_seven h5 h7

def afterThreeTraces : Set stablePlane :=
  ⋃ i : Fin 9, ⋃ (_ : i ≠ 0 ∧ i ≠ 8 ∧ i ≠ 5), diskTrace i

/-- Every surviving original index is considered; no extra pairwise
intersection is silently discarded. -/
theorem fifth_entire_attachment :
    diskTrace 5 ∩ afterThreeTraces = diskTrace 5 ∩ diskTrace 2 := by
  apply Subset.antisymm
  · rintro x ⟨h5,h⟩
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp h
    refine ⟨h5,?_⟩
    fin_cases i
    · exact (hi.1 rfl).elim
    · exact (disjoint_left.mp fifth_disjoint_one h5.1 hx.1).elim
    · exact hx
    · exact (disjoint_left.mp fifth_disjoint_three h5.1 hx.1).elim
    · exact (disjoint_left.mp (fourth_trace_disjoint_all_other_traces 5 (by decide)) hx h5).elim
    · exact (hi.2.2 rfl).elim
    · exact (disjoint_left.mp fifth_disjoint_six h5.1 hx.1).elim
    · exact (disjoint_left.mp fifth_disjoint_seven h5.1 hx.1).elim
    · exact (hi.2.1 rfl).elim
  · rintro x ⟨h5,h2⟩
    exact ⟨h5,mem_iUnion₂.mpr ⟨2,by decide,h2⟩⟩

end RauzyN4.R148ActualFifthTraceInterface

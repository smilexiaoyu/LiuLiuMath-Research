import RauzyN4.R148ActualFirstTraceCollapse

/-! A second lossless leaf reduction: the original trace with index 8.
All its meetings with the complete remaining attachment are accounted for.
A balanced singleton is absorbed only after genuine membership in trace5.
No graph, selected bridge, or good-cover assumption supplies this interface. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualTerminalTraceInterface
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortRootIdentifications
open R148ActualRecursiveOpenDiskPorts
open R148ActualRecursivePortDecomposition R148ActualMacroPredecessorNormalization
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroFourContacts
open R148ActualFirstMacroCompleteContacts R148ActualFirstMacroNineDiskTraces
open R148ActualNineDiskFrames R148ActualFourthTraceSeparation
open R148ActualSeventhCellRegrouping R148ActualRegroupedTraceContraction
open R148ActualFirstTraceInterface R148ActualFirstTraceCollapse
open R148ActualFirstMacroFiniteExclusions
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- A one-step shifted tile is contained in the entire same-shift original tile. -/
theorem one_step_overlap (u v : PairWord) (q : Z4)
    (hl : v.length = u.length + 1)
    (hs : wordShift v = wordShift u + (integerM^[u.length]) q)
    (hq : IsA3 q) {x : stablePlane}
    (hx : x ∈ wordHomeomorph u '' planeTranslate 0)
    (hy : x ∈ wordHomeomorph v '' planeTranslate 0) :
    ∃ a : stablePlane, (a:R4) ∈ originalTile ∩ translatedTile q ∧
      wordHomeomorph u a = x := by
  obtain ⟨a,ha,hea⟩ := hx
  obtain ⟨b,hb,heb⟩ := hy
  have he : a = planeBranch q b := (wordHomeomorph u).injective
    ((hea.trans heb.symm).trans (wordHomeomorph_comp_planeBranch u v q hl hs b))
  have hbT : (b:R4) ∈ originalTile := by
    simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hb
  refine ⟨a,⟨?_,?_⟩,hea⟩
  · simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using ha
  · rw [he]
    change proj q + H (b:R4) - latticeVec q ∈ originalTile
    rw [proj_on_a3 hq,add_sub_cancel_left]
    exact Coloured.tile_subset 0 ⟨(b:R4),hbT,rfl⟩

theorem one_step_images_disjoint (u v : PairWord) (q : Z4)
    (hl : v.length = u.length + 1)
    (hs : wordShift v = wordShift u + (integerM^[u.length]) q)
    (hq : IsA3 q) (hq0 : q ≠ 0) (hbad : q ∉ eighteenShifts) :
    Disjoint (wordHomeomorph u '' planeTranslate 0)
      (wordHomeomorph v '' planeTranslate 0) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,_⟩ := one_step_overlap u v q hl hs hq hx hy
  exact hbad ((complete_neighbor_classification q).mp ⟨hq,hq0,⟨(a:R4),ha⟩⟩)

theorem terminal_disjoint_second : Disjoint (diskPiece 8) (diskPiece 1) :=
  ((equal_scale_images_disjoint (frameWord 1) (frameWord 8) ![-2,2,0,0]
    (by decide) (by decide) (by decide) (by decide) (by decide)).mono
      (diskPiece_in_frame_tile 1) (diskPiece_in_frame_tile 8)).symm

theorem terminal_disjoint_seven : Disjoint (diskPiece 8) (diskPiece 7) :=
  ((one_step_images_disjoint (frameWord 7) (frameWord 8) ![1,-2,1,0]
    (by decide) (by decide) (by decide) (by decide) (by decide)).mono
      (diskPiece_in_frame_tile 7) (diskPiece_in_frame_tile 8)).symm

def newFrame : stablePlane ≃ₜ stablePlane := wordHomeomorph (word firstMacroNew1)

theorem terminal_in_new_frame : diskPiece 8 = newFrame '' planeRoot 2 := by
  have he (z : stablePlane) : diskFrame 8 z = newFrame (planeLatticeShift (rootAt 2) z) := by
    rw [diskFrame_eq_word]
    exact wordHomeomorph_comp_planeLatticeShift _ _ (rootAt 2) (by decide) (by decide) z
  change diskFrame 8 '' planeRoot 9 = _
  rw [image_congr (fun z _ => he z),←image_image,opposite_root_translation 2 9 (by decide)]

theorem sixth_in_new_frame : diskPiece 6 = newFrame '' planeRoot 10 := by
  apply image_congr
  intro z _
  exact diskFrame_eq_word 6 z

theorem terminal_disjoint_six : Disjoint (diskPiece 8) (diskPiece 6) := by
  rw [terminal_in_new_frame,sixth_in_new_frame]
  apply (disjoint_image_iff newFrame.injective).mpr
  apply disjoint_left.mpr
  intro x h2 h10
  have hn : (rootJointSet ({2,10} : Finset (Fin 12))).Nonempty :=
    ⟨(x:R4),(rootJoint_pair_mem _ _ _).mpr ⟨h2.1,h2.2,h10.2⟩⟩
  exact (by decide : ({2,10} : Finset (Fin 12)) ∉ allowedRootFamilies)
    ((root_joint_nonempty_iff (by simp)).mp hn)

theorem terminal_disjoint_three : Disjoint (diskPiece 8) (diskPiece 3) := by
  apply disjoint_left.mpr
  intro x h8 h3
  have h4 : x ∈ diskPiece 4 :=
    ((all_sixteen_whole_contacts 0 6).trans (whole_models_as_disks 0 6)).subset
      ⟨(piece_in_whole_contact 3 h3).1,(piece_in_whole_contact 8 h8).2⟩
  exact disjoint_left.mp piece4_disjoint_piece3 h4 h3

theorem terminal_disjoint_group : Disjoint (diskPiece 8) groupClosed := by
  apply disjoint_left.mpr
  intro x h8 hG
  rcases hG with h3 | h6 | h7
  · exact disjoint_left.mp terminal_disjoint_three h8 h3
  · exact disjoint_left.mp terminal_disjoint_six h8 h6
  · exact disjoint_left.mp terminal_disjoint_seven h8 h7

def terminalTie : stablePlane := wordHomeomorph (word (firstCutCell 4)) (kernelPoint 67)

private theorem periodic_eq_bank (a : Mask) (k : Coloured.Kernel.WitnessId)
    (hn : periodNumerator a = Coloured.Kernel.witnessNum k) :
    periodicPoint a = (kernelPoint k:R4) := by
  rw [periodicPoint_as_thirdPoint,hn]
  change thirdPoint _ = Coloured.Kernel.rationalPoint _
  unfold thirdPoint Coloured.Kernel.rationalPoint
  norm_num [Coloured.Kernel.witnessDenominator]

theorem second_terminal_joint_subset_tie : diskPiece 2 ∩ diskPiece 8 ⊆ {terminalTie} := by
  rintro x ⟨h2,h8⟩
  obtain ⟨a,ha,he⟩ := one_step_overlap (frameWord 2) (frameWord 8) ![1,-1,1,-1]
    (by decide) (by decide) (by decide)
    (diskPiece_in_frame_tile 2 h2) (diskPiece_in_frame_tile 8 h8)
  rw [balanced_contact_eq_singleton (by decide : (![1,-1,1,-1] : Z4) ∈ sixBalanced)] at ha
  have hb : balancedPoint ![1,-1,1,-1] = (kernelPoint 67:R4) :=
    periodic_eq_bank _ _ (by decide)
  have ha' : a = kernelPoint 67 := Subtype.ext ((mem_singleton_iff.mp ha).trans hb)
  exact he.symm.trans (congrArg (wordHomeomorph (frameWord 2)) ha')

theorem terminalTie_mem_fifth : terminalTie ∈ diskPiece 5 := by
  have he : terminalTie = wordHomeomorph (word (firstCutCell 6 ++ [0])) (kernelPoint 125) :=
    bank_images_equal _ _ 67 125 (by decide)
  have hp : kernelPoint 125 ∈ planeRoot 10 := by
    have hb : periodicPoint (![true,true,false,false] : Mask) = (kernelPoint 125:R4) :=
      periodic_eq_bank _ _ (by decide)
    refine ⟨kernelPoint_mem_original_tile 125,?_⟩
    change (kernelPoint 125:R4) ∈ translatedTile (rootAt 10)
    rw [←hb]
    exact (periodicPoint_tile_iff (by decide) (rootAt_a3 10)).mpr (by decide)
  refine ⟨kernelPoint 125,hp,?_⟩
  rw [diskFrame_eq_word]
  exact he.symm

/-- ALL other traces are used here, not a chosen spanning-tree edge. -/
theorem terminal_trace_joint_absorbed (i : Fin 9) (hi : i ≠ 8) :
    diskTrace 8 ∩ diskTrace i ⊆ diskTrace 5 := by
  rintro x ⟨h8,hx⟩
  fin_cases i
  · have h4 : x ∈ diskPiece 4 :=
      ((all_sixteen_whole_contacts 0 6).trans (whole_models_as_disks 0 6)).subset
        ⟨(piece_in_whole_contact 0 hx.1).1,(piece_in_whole_contact 8 h8.1).2⟩
    exact (disjoint_left.mp piece4_disjoint_piece0 h4 hx.1).elim
  · exact (disjoint_left.mp terminal_disjoint_second h8.1 hx.1).elim
  · have he : x = terminalTie := second_terminal_joint_subset_tie ⟨hx.1,h8.1⟩
    exact ⟨he.symm ▸ terminalTie_mem_fifth,h8.2⟩
  · exact (disjoint_left.mp terminal_disjoint_three h8.1 hx.1).elim
  · exact (disjoint_left.mp (fourth_trace_disjoint_all_other_traces 8 (by decide)) hx h8).elim
  · exact hx
  · exact (disjoint_left.mp terminal_disjoint_six h8.1 hx.1).elim
  · exact (disjoint_left.mp terminal_disjoint_seven h8.1 hx.1).elim
  · exact (hi rfl).elim

def afterTwoTraces : Set stablePlane := ⋃ i : Fin 9, ⋃ (_ : i ≠ 0 ∧ i ≠ 8), diskTrace i

theorem terminal_entire_attachment :
    diskTrace 8 ∩ afterTwoTraces = diskTrace 8 ∩ diskTrace 5 := by
  apply Subset.antisymm
  · rintro x ⟨h8,h⟩
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp h
    exact ⟨h8,terminal_trace_joint_absorbed i hi.2 ⟨h8,hx⟩⟩
  · rintro x ⟨h8,h5⟩
    exact ⟨h8,mem_iUnion₂.mpr ⟨5,by decide,h5⟩⟩

end RauzyN4.R148ActualTerminalTraceInterface

import RauzyN4.R148ActualFourthTraceTie

/-! Exact separation from all EIGHT other complete disk carriers, followed
by the unchanged open restriction. A single discarded tie is the entire
closed intersection; no incidence graph or sample replaces a whole set. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualFourthTraceSeparation
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortRootIdentifications R148ActualRecursiveOpenDiskPorts
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroOpenRetention
open R148ActualFirstMacroFourContacts R148ActualFirstMacroCompleteContacts
open R148ActualFirstMacroNineDiskTraces R148ActualNineDiskFrames R148ActualFourthTraceTie
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000

/-- A negative complete-neighbor certificate excludes the whole affine tiles. -/
theorem equal_scale_images_disjoint (u v : PairWord) (q : Z4)
    (hlen : v.length = u.length)
    (hs : wordShift v = wordShift u + (integerM^[u.length]) q)
    (hq : IsA3 q) (hq0 : q ≠ 0) (hbad : q ∉ eighteenShifts) :
    Disjoint (wordHomeomorph u '' planeTranslate 0)
      (wordHomeomorph v '' planeTranslate 0) := by
  apply disjoint_left.mpr
  rintro x ⟨a,ha,hea⟩ ⟨b,hb,heb⟩
  have he : a = planeLatticeShift q b :=
    (wordHomeomorph u).injective
      ((hea.trans heb.symm).trans (wordHomeomorph_comp_planeLatticeShift u v q hlen hs b))
  have haq : a ∈ planeTranslate q :=
    he.symm ▸ ((planeLatticeShift_tile hq).subset ⟨b,hb,rfl⟩)
  have hat : (a:R4) ∈ originalTile := by
    change (a:R4) ∈ translatedTile 0 at ha
    rwa [translatedTile_zero] at ha
  exact hbad ((complete_neighbor_classification q).mp ⟨hq,hq0,⟨(a:R4),hat,haq⟩⟩)

theorem diskPiece_in_frame_tile (i : Fin 9) :
    diskPiece i ⊆ wordHomeomorph (frameWord i) '' planeTranslate 0 := by
  rintro x ⟨y,hy,rfl⟩
  rw [diskFrame_eq_word]
  refine ⟨y,?_,rfl⟩
  change (y:R4) ∈ translatedTile 0
  rw [translatedTile_zero]
  exact hy.1

theorem piece4_disjoint_piece0 : Disjoint (diskPiece 4) (diskPiece 0) :=
  ((equal_scale_images_disjoint (frameWord 0) (frameWord 4) ![0,-2,2,0]
    (by decide) (by decide) (by decide) (by decide) (by decide)).mono
      (diskPiece_in_frame_tile 0) (diskPiece_in_frame_tile 4)).symm

theorem piece4_disjoint_piece3 : Disjoint (diskPiece 4) (diskPiece 3) :=
  ((equal_scale_images_disjoint (frameWord 3) (frameWord 4) ![1,-2,1,0]
    (by decide) (by decide) (by decide) (by decide) (by decide)).mono
      (diskPiece_in_frame_tile 3) (diskPiece_in_frame_tile 4)).symm

def pieceNewSide : Fin 9 → Fin 2 := ![0,1,1,0,0,1,1,1,1]
def pieceOldSlot : Fin 9 → Fin 8 := ![0,1,2,5,6,4,5,5,6]

theorem piece_in_whole_contact (i : Fin 9) :
    diskPiece i ⊆ planeCell (firstCutCell (newIndex (pieceNewSide i))) ∩
      planeCell (firstCutCell (oldIndex (pieceOldSlot i))) := by
  intro x hx
  apply ((all_sixteen_whole_contacts (pieceNewSide i) (pieceOldSlot i)).trans
    (whole_models_as_disks (pieceNewSide i) (pieceOldSlot i))).symm.subset
  fin_cases i
  · exact hx
  · exact hx
  · exact hx
  · exact hx
  · exact hx
  · exact hx
  · exact Or.inl hx
  · exact Or.inr hx
  · exact hx

/-- Every candidate joint involving disk four is addressed. Except for
itself and disk eight, the COMPLETE closed joint is empty. -/
theorem fourth_piece_all_other_disjoint (i : Fin 9) (hi : i ≠ 4) (hi8 : i ≠ 8) :
    Disjoint (diskPiece 4) (diskPiece i) := by
  apply disjoint_left.mpr
  intro x h4 hx
  have hN := (piece_in_whole_contact 4 h4).1
  have hO := (piece_in_whole_contact i hx).2
  fin_cases i
  · exact disjoint_left.mp piece4_disjoint_piece0 h4 hx
  · have ht : x = R148ActualFirstMacroTripleWitness.firstTiePoint :=
      R148ActualFirstMacroFourContacts.first_new0_old3_whole_singleton.subset ⟨hN,hO⟩
    have ho2 : x ∈ planeCell firstMacroOld2 := ht.symm ▸
      R148ActualFirstMacroTripleWitness.first_tie_point_whole_memberships.2.2
    have h0 : x ∈ diskPiece 0 :=
      ((all_sixteen_whole_contacts 0 0).trans (whole_models_as_disks 0 0)).subset ⟨hN,ho2⟩
    exact disjoint_left.mp piece4_disjoint_piece0 h4 h0
  · exact (new0_old4_empty.subset ⟨hN,hO⟩).elim
  · exact disjoint_left.mp piece4_disjoint_piece3 h4 hx
  · exact hi rfl
  · exact (new0_old6_empty.subset ⟨hN,hO⟩).elim
  · have h3 : x ∈ diskPiece 3 :=
      ((all_sixteen_whole_contacts 0 5).trans (whole_models_as_disks 0 5)).subset ⟨hN,hO⟩
    exact disjoint_left.mp piece4_disjoint_piece3 h4 h3
  · have h3 : x ∈ diskPiece 3 :=
      ((all_sixteen_whole_contacts 0 5).trans (whole_models_as_disks 0 5)).subset ⟨hN,hO⟩
    exact disjoint_left.mp piece4_disjoint_piece3 h4 h3
  · exact hi8 rfl

def otherClosedPieces : Set stablePlane := ⋃ i : Fin 9, ⋃ (_ : i ≠ 4), diskPiece i

theorem fourth_whole_intersection_with_all_others :
    diskPiece 4 ∩ otherClosedPieces = {fourthTiePoint} := by
  apply Subset.antisymm
  · rintro x ⟨h4,hh⟩
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hh
    by_cases he : i = 8
    · subst i
      exact piece4_inter_piece8_whole_singleton.subset ⟨h4,hx⟩
    · exact False.elim (disjoint_left.mp (fourth_piece_all_other_disjoint i hi he) h4 hx)
  · intro x hx
    have hp := piece4_inter_piece8_whole_singleton.symm.subset hx
    exact ⟨hp.1,mem_iUnion₂.mpr ⟨8,by decide,hp.2⟩⟩

theorem fourth_trace_disjoint_all_other_traces (i : Fin 9) (hi : i ≠ 4) :
    Disjoint (diskTrace 4) (diskTrace i) := by
  apply disjoint_left.mpr
  rintro x ⟨h4,hu⟩ ⟨hx,_⟩
  have he : x = fourthTiePoint := fourth_whole_intersection_with_all_others.subset
    ⟨h4,mem_iUnion₂.mpr ⟨i,hi,hx⟩⟩
  exact fourth_tie_not_mem_same_U0 (he ▸ hu)

theorem all_fourth_trace_intersections (i : Fin 9) :
    diskTrace 4 ∩ diskTrace i = if i = 4 then diskTrace 4 else ∅ := by
  by_cases hi : i = 4
  · subst i
    simp
  · rw [if_neg hi]
    exact disjoint_iff_inter_eq_empty.mp (fourth_trace_disjoint_all_other_traces i hi)

/-- EVERY higher joint containing this trace and any other trace vanishes. -/
theorem fourth_higher_open_joint_empty (I : Finset (Fin 9))
    (h4 : 4 ∈ I) (hother : ∃ i ∈ I, i ≠ 4) :
    (⋂ i ∈ I, diskTrace i) = ∅ := by
  obtain ⟨i,hi,hne⟩ := hother
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact disjoint_left.mp (fourth_trace_disjoint_all_other_traces i hne)
    (mem_iInter₂.mp hx 4 h4) (mem_iInter₂.mp hx i hi)

end RauzyN4.R148ActualFourthTraceSeparation

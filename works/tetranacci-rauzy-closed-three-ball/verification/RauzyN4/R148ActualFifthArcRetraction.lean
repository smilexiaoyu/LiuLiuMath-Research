import RauzyN4.R148ActualFifthTraceInterface

/-! The WHOLE next interface is root11's perimeter-slot0 arc in the
actual old4 frame. Its strict parameters stay in the unchanged U0 by
complete three-tile/return-colour retention, not by sampled bridge points. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualFifthArcRetraction
open ReversingZipper OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortRootIdentifications R148ActualRecursiveOpenDiskPorts
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroOpenRetention
open R148ActualFirstMacroFourContacts R148ActualFirstMacroCompleteContacts
open R148ActualFirstMacroNineDiskTraces R148ActualNineDiskFrames
open R148ActualFifthTraceInterface R148ActualFiveTraceBridges
open R148SelectedTripleRootNeighborhoods R148ActualRootArcExclusiveNeighborhoods
open R148ReturnColourSaturation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def secondFrame : stablePlane ≃ₜ stablePlane := wordHomeomorph (word (firstCutCell 4))

theorem old4_old6_complete_root9 :
    planeCell (firstCutCell 4) ∩ planeCell (firstCutCell 6) =
      secondFrame '' planeRoot 9 := by
  rw [inter_comm]
  exact equal_scale_pair_root (firstCutCell 4) (firstCutCell 6) 9 (by decide) (by decide)

def fifthArc : Set stablePlane := secondFrame '' (Subtype.val ⁻¹' perimeterPiece 11 0)
def fifthArcTrace : Set stablePlane := fifthArc ∩ firstMacroU0

/-- Exact triple intersection in a common original frame. No converse
membership is inferred from pairwise nonemptiness. -/
theorem entire_closed_fifth_second_joint : diskPiece 5 ∩ diskPiece 2 = fifthArc := by
  have h2 : diskPiece 2 = planeCell firstMacroNew1 ∩ planeCell (firstCutCell 4) :=
    ((all_sixteen_whole_contacts 1 2).trans (whole_models_as_disks 1 2)).symm
  have h5 : diskPiece 5 = planeCell firstMacroNew1 ∩ planeCell (firstCutCell 6) :=
    ((all_sixteen_whole_contacts 1 4).trans (whole_models_as_disks 1 4)).symm
  have he : diskPiece 5 ∩ diskPiece 2 =
      diskPiece 2 ∩ (planeCell (firstCutCell 4) ∩ planeCell (firstCutCell 6)) := by
    ext x
    constructor
    · intro h
      exact ⟨h.2,(h2.subset h.2).2,(h5.subset h.1).2⟩
    · intro h
      exact ⟨h5.symm.subset ⟨(h2.subset h.1).1,h.2.2⟩,h.1⟩
  rw [he,old4_old6_complete_root9]
  change (secondFrame '' planeRoot 11) ∩ (secondFrame '' planeRoot 9) = fifthArc
  rw [←image_inter secondFrame.injective]
  apply congrArg (fun S : Set stablePlane => secondFrame '' S)
  ext x
  have hf : rootArcFamily (perimeterArc 11 0) = ({11,9} : Finset (Fin 12)) := by decide
  change ((x:R4) ∈ rootContact 11 ∧ (x:R4) ∈ rootContact 9) ↔
    (x:R4) ∈ rootJointSet (rootArcFamily (perimeterArc 11 0))
  rw [hf,rootJoint_pair_mem]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩⟩

private theorem cut_inter (K L U : Set stablePlane) :
    (K ∩ U) ∩ (L ∩ U) = (K ∩ L) ∩ U := by
  ext x
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,
    fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩

theorem entire_fifth_interface : diskTrace 5 ∩ afterThreeTraces = fifthArcTrace :=
  fifth_entire_attachment.trans
    ((cut_inter (diskPiece 5) (diskPiece 2) firstMacroU0).trans
      (congrArg (fun S : Set stablePlane => S ∩ firstMacroU0)
        entire_closed_fifth_second_joint))

def arcSource (t : Interval) : stablePlane :=
  ⟨(perimeterHomeomorph 11 0 t:R4),originalTile_subset_plane (by
    simpa only [translatedTile_zero] using
      (perimeterHomeomorph 11 0 t).property 0 (rootFamily_zero _))⟩

def fifthArcMap : C(Interval,stablePlane) :=
  ⟨fun t => secondFrame (arcSource t),secondFrame.continuous.comp
      ((continuous_subtype_val.comp (perimeterHomeomorph 11 0).continuous).subtype_mk _)⟩

theorem fifthArcMap_injective : Function.Injective fifthArcMap := by
  intro s t h
  apply (perimeterHomeomorph 11 0).injective
  exact Subtype.ext (congrArg (fun x : stablePlane => (x:R4)) (secondFrame.injective h))

theorem fifthArcMap_range : range fifthArcMap = fifthArc := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨arcSource t,(perimeterHomeomorph 11 0 t).property,rfl⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨t,ht⟩ := (perimeterHomeomorph 11 0).surjective ⟨(y:R4),hy⟩
    refine ⟨t,?_⟩
    have hv : arcSource t = y := Subtype.ext (congrArg (fun z : ↥(perimeterPiece 11 0) => (z:R4)) ht)
    exact (congrArg secondFrame hv).trans he

/-- Each and every strict parameter; both optional endpoints are left
exactly as the same U0 retains them. -/
theorem every_strict_fifth_parameter_retained (t : Interval)
    (ht0 : (0:ℝ) < t) (ht1 : (t:ℝ) < 1) : fifthArcMap t ∈ firstMacroU0 := by
  have hf : rootArcFamily (perimeterArc 11 0) = ({11,9} : Finset (Fin 12)) := by decide
  have hx := (perimeterHomeomorph 11 0 t).property
  have hr : (arcSource t:R4) ∈ rootContact 11 ∧ (arcSource t:R4) ∈ rootContact 9 := by
    change (arcSource t:R4) ∈ rootJointSet (rootArcFamily (perimeterArc 11 0)) at hx
    rw [hf,rootJoint_pair_mem] at hx
    exact ⟨⟨hx.1,hx.2.1⟩,⟨hx.1,hx.2.2⟩⟩
  have hleft : (arcSource t:R4) ≠ perimeterVertex 11 0 := by
    intro he
    have ht := congrArg (fun s : Interval => (s:ℝ))
      ((perimeterHomeomorph 11 0).injective (Subtype.ext (he.trans (perimeter_left 11 0).symm)))
    exact (ne_of_gt ht0) ht
  have hright : (arcSource t:R4) ≠ perimeterVertex 11 (FourArcCircle.next 0) := by
    intro he
    have ht := congrArg (fun s : Interval => (s:ℝ))
      ((perimeterHomeomorph 11 0).injective (Subtype.ext (he.trans (perimeter_right 11 0).symm)))
    exact (ne_of_lt ht1) ht
  have ht : arcSource t ∈ tripleExclusiveRegion 11 9 := by
    intro hb
    obtain ⟨q,hq,hq0,hq11,hq9,hxq⟩ := (mem_tripleOtherCover_iff 11 9 (arcSource t:R4)).mp hb
    apply no_other_tile_of_perimeter_interior 11 0
      (perimeterHomeomorph 11 0 t).property hleft hright q hq hq0 _ hxq
    rw [hf]
    simpa only [rootFamily,Finset.image_insert,Finset.image_singleton,
      Finset.mem_insert,Finset.mem_singleton,not_or] using ⟨hq0,hq11,hq9⟩
  let N := selectedTripleRegion 11 9 {0} {0}
  have hn : arcSource t ∈ N := ⟨ht,
    root_avoids_excluded 11 {0} (all_excluded_colours.1 3) ⟨_,hr.1⟩,
    root_avoids_excluded 9 {0} (all_excluded_colours.2 3) ⟨_,hr.2⟩⟩
  have hsub : secondFrame '' N ⊆ firstCutUnion :=
    (image_mono (selectedTripleRegion_subset 11 9 {0} {0})).trans (by
      rw [image_union]
      exact union_subset (first_pair_image_subset 3) (second_pair_image_subset 3))
  have ho := secondFrame.isOpenMap N (selectedTripleRegion_isOpen 11 9 {0} {0})
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds ⟨_,hn,rfl⟩) hsub)

/-- All seam/retention inputs of the generic relative collapse are proved
here for the unchanged original trace. -/
theorem exists_fifth_trace_seam_fixed_homotopy :
    ∃ r : C(↥(diskTrace 5),↥(diskTrace 5)),
      ∃ H : (ContinuousMap.id ↥(diskTrace 5)).Homotopy r,
        (∀ x, (r x:stablePlane) ∈ fifthArc) ∧
        (∀ x : ↥(diskTrace 5), (x:stablePlane) ∈ fifthArc →
          ∀ t : unitInterval, H (t,x) = x) := by
  have hs : range fifthArcMap ∩ firstMacroU0 ⊆ diskPiece 5 := by
    rw [fifthArcMap_range]
    exact fun x hx => (entire_closed_fifth_second_joint.symm.subset hx.1).1
  obtain ⟨r,H,hr,hfix⟩ := R148ArcTraceRelativeCollapse.arc_trace_seam_fixed
    (diskPiece 5) firstMacroU0 (wholeDiskMap 5)
    (R148ActualNineOpenDiskRetention.all_nine_model_open_disks_retained 5)
    fifthArcMap fifthArcMap_injective every_strict_fifth_parameter_retained hs
  rw [fifthArcMap_range] at hr hfix
  exact ⟨r,H,hr,hfix⟩

end RauzyN4.R148ActualFifthArcRetraction

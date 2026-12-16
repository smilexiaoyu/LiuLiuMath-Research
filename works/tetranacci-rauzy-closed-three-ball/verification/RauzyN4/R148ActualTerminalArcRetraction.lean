import RauzyN4.R148ActualTerminalTraceInterface
import RauzyN4.R148ArcTraceRelativeCollapse

/-! The entire terminal interface is the original root10 perimeter-slot2
arc in frame5. Every strict parameter is in the SAME U0; any retained
endpoints remain unchanged. Relative collapse is then instantiated. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualTerminalArcRetraction
open ReversingZipper OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortRootIdentifications R148ActualRecursiveOpenDiskPorts
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroNineDiskTraces
open R148ActualNineDiskFrames R148ActualFirstTraceInterface
open R148ActualTerminalTraceInterface R148ActualFiveTraceBridges
open R148SelectedTripleRootNeighborhoods R148ActualRootArcExclusiveNeighborhoods
open R148ReturnColourSaturation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def fifthFrame : stablePlane ≃ₜ stablePlane := wordHomeomorph (frameWord 5)

theorem terminal_in_fifth_frame :
    diskPiece 8 = fifthFrame '' (planeLatticeShift (rootAt 7) '' planeRoot 9) := by
  have he (z : stablePlane) : diskFrame 8 z = fifthFrame (planeLatticeShift (rootAt 7) z) := by
    rw [diskFrame_eq_word]
    exact wordHomeomorph_comp_planeLatticeShift _ _ (rootAt 7) (by decide) (by decide) z
  change diskFrame 8 '' planeRoot 9 = _
  rw [image_image]
  exact image_congr (fun z _ => he z)

theorem fifth_in_fifth_frame : diskPiece 5 = fifthFrame '' planeRoot 10 := by
  apply image_congr
  intro z _
  exact diskFrame_eq_word 5 z

theorem root_triangle_complete_arc :
    planeRoot 10 ∩ (planeLatticeShift (rootAt 7) '' planeRoot 9) =
      (Subtype.val ⁻¹' perimeterPiece 10 2 : Set stablePlane) := by
  have hf : rootArcFamily (perimeterArc 10 2) = ({10,7} : Finset (Fin 12)) := by decide
  have hv : rootAt 10 = rootAt 7 + rootAt 9 := by decide
  ext x
  change (x ∈ planeRoot 10 ∧ x ∈ planeLatticeShift (rootAt 7) '' planeRoot 9) ↔
    (x:R4) ∈ rootJointSet (rootArcFamily (perimeterArc 10 2))
  rw [hf,rootJoint_pair_mem]
  constructor
  · rintro ⟨h10,y,hy,he⟩
    have hy0 : y ∈ planeTranslate 0 := by
      simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hy.1
    exact ⟨h10.1,h10.2,(planeLatticeShift_tile (rootAt_a3 7)).subset ⟨y,hy0,he⟩⟩
  · rintro ⟨hx0,hx10,hx7⟩
    refine ⟨⟨hx0,hx10⟩, (planeLatticeShift (rootAt 7)).symm x, ?_,
      (planeLatticeShift (rootAt 7)).apply_symm_apply x⟩
    change ((x:R4)-proj (rootAt 7) ∈ originalTile) ∧
      ((x:R4)-proj (rootAt 7)-latticeVec (rootAt 9) ∈ originalTile)
    constructor
    · change (x:R4)-latticeVec (rootAt 7) ∈ originalTile at hx7
      simpa only [proj_on_a3 (rootAt_a3 7)] using hx7
    · have h : latticeVec (rootAt 10) = latticeVec (rootAt 7) + latticeVec (rootAt 9) := by
        rw [hv,latticeVec_add]
      change (x:R4)-latticeVec (rootAt 10) ∈ originalTile at hx10
      simpa only [proj_on_a3 (rootAt_a3 7),h,sub_sub] using hx10

def terminalArc : Set stablePlane := fifthFrame '' (Subtype.val ⁻¹' perimeterPiece 10 2)
def terminalArcTrace : Set stablePlane := terminalArc ∩ firstMacroU0

theorem entire_closed_terminal_fifth_joint :
    diskPiece 8 ∩ diskPiece 5 = terminalArc := by
  rw [inter_comm,terminal_in_fifth_frame,fifth_in_fifth_frame,
    ←image_inter fifthFrame.injective,root_triangle_complete_arc]
  rfl

private theorem cut_inter (K L U : Set stablePlane) :
    (K ∩ U) ∩ (L ∩ U) = (K ∩ L) ∩ U := by
  ext x
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,
    fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩⟩

theorem entire_terminal_interface : diskTrace 8 ∩ afterTwoTraces = terminalArcTrace :=
  terminal_entire_attachment.trans
    ((cut_inter (diskPiece 8) (diskPiece 5) firstMacroU0).trans
      (congrArg (fun S : Set stablePlane => S ∩ firstMacroU0)
        entire_closed_terminal_fifth_joint))

def arcSource (t : Interval) : stablePlane :=
  ⟨(perimeterHomeomorph 10 2 t:R4),originalTile_subset_plane (by
    simpa only [translatedTile_zero] using
      (perimeterHomeomorph 10 2 t).property 0 (rootFamily_zero _))⟩

def terminalArcMap : C(Interval,stablePlane) :=
  ⟨fun t => fifthFrame (arcSource t),fifthFrame.continuous.comp
    ((continuous_subtype_val.comp (perimeterHomeomorph 10 2).continuous).subtype_mk _)⟩

theorem terminalArcMap_injective : Function.Injective terminalArcMap := by
  intro s t h
  apply (perimeterHomeomorph 10 2).injective
  exact Subtype.ext (congrArg (fun x : stablePlane => (x:R4)) (fifthFrame.injective h))

theorem terminalArcMap_range : range terminalArcMap = terminalArc := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨arcSource t,(perimeterHomeomorph 10 2 t).property,rfl⟩
  · rintro ⟨y,hy,he⟩
    obtain ⟨t,ht⟩ := (perimeterHomeomorph 10 2).surjective ⟨(y:R4),hy⟩
    refine ⟨t,?_⟩
    have hv : arcSource t = y := Subtype.ext (congrArg (fun z : ↥(perimeterPiece 10 2) => (z:R4)) ht)
    exact (congrArg fifthFrame hv).trans he

/-- All strict parameters, without replacing optional endpoints. -/
theorem every_strict_terminal_parameter_retained (t : Interval)
    (ht0 : (0:ℝ) < t) (ht1 : (t:ℝ) < 1) : terminalArcMap t ∈ firstMacroU0 := by
  have hf : rootArcFamily (perimeterArc 10 2) = ({10,7} : Finset (Fin 12)) := by decide
  have hx := (perimeterHomeomorph 10 2 t).property
  have hr : (arcSource t:R4) ∈ rootContact 10 ∧ (arcSource t:R4) ∈ rootContact 7 := by
    change (arcSource t:R4) ∈ rootJointSet (rootArcFamily (perimeterArc 10 2)) at hx
    rw [hf,rootJoint_pair_mem] at hx
    exact ⟨⟨hx.1,hx.2.1⟩,⟨hx.1,hx.2.2⟩⟩
  have hleft : (arcSource t:R4) ≠ perimeterVertex 10 2 := by
    intro he
    have ht := congrArg (fun s : Interval => (s:ℝ))
      ((perimeterHomeomorph 10 2).injective (Subtype.ext (he.trans (perimeter_left 10 2).symm)))
    exact (ne_of_gt ht0) ht
  have hright : (arcSource t:R4) ≠ perimeterVertex 10 (FourArcCircle.next 2) := by
    intro he
    have ht := congrArg (fun s : Interval => (s:ℝ))
      ((perimeterHomeomorph 10 2).injective (Subtype.ext (he.trans (perimeter_right 10 2).symm)))
    exact (ne_of_lt ht1) ht
  have ht : arcSource t ∈ tripleExclusiveRegion 10 7 := by
    intro hb
    obtain ⟨q,hq,hq0,hq10,hq7,hxq⟩ := (mem_tripleOtherCover_iff 10 7 (arcSource t:R4)).mp hb
    apply no_other_tile_of_perimeter_interior 10 2
      (perimeterHomeomorph 10 2 t).property hleft hright q hq hq0 _ hxq
    rw [hf]
    simpa only [rootFamily,Finset.image_insert,Finset.image_singleton,
      Finset.mem_insert,Finset.mem_singleton,not_or] using ⟨hq0,hq10,hq7⟩
  let N := selectedTripleRegion 10 7 Finset.univ Finset.univ
  have hn : arcSource t ∈ N := ⟨ht,
    root_avoids_excluded 10 Finset.univ (by simp) ⟨_,hr.1⟩,
    root_avoids_excluded 7 Finset.univ (by simp) ⟨_,hr.2⟩⟩
  have hsub : fifthFrame '' N ⊆ firstCutUnion :=
    (image_mono (selectedTripleRegion_subset 10 7 Finset.univ Finset.univ)).trans (by
      rw [image_union]
      exact union_subset (first_pair_image_subset 4) (second_pair_image_subset 4))
  have ho := fifthFrame.isOpenMap N (selectedTripleRegion_isOpen 10 7 Finset.univ Finset.univ)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds ⟨_,hn,rfl⟩) hsub)

/-- No retraction, model-retention or interface parameter is caller supplied. -/
theorem exists_terminal_trace_seam_fixed_homotopy :
    ∃ r : C(↥(diskTrace 8),↥(diskTrace 8)),
      ∃ H : (ContinuousMap.id ↥(diskTrace 8)).Homotopy r,
        (∀ x, (r x:stablePlane) ∈ terminalArc) ∧
        (∀ x : ↥(diskTrace 8), (x:stablePlane) ∈ terminalArc →
          ∀ t : unitInterval, H (t,x) = x) := by
  have hs : range terminalArcMap ∩ firstMacroU0 ⊆ diskPiece 8 := by
    rw [terminalArcMap_range]
    exact fun x hx => (entire_closed_terminal_fifth_joint.symm.subset hx.1).1
  obtain ⟨r,H,hr,hfix⟩ := R148ArcTraceRelativeCollapse.arc_trace_seam_fixed
    (diskPiece 8) firstMacroU0 (wholeDiskMap 8)
    (R148ActualNineOpenDiskRetention.all_nine_model_open_disks_retained 8)
    terminalArcMap terminalArcMap_injective every_strict_terminal_parameter_retained hs
  rw [terminalArcMap_range] at hr hfix
  exact ⟨r,H,hr,hfix⟩

end RauzyN4.R148ActualTerminalArcRetraction

import RauzyN4.R148SelectedMacroFrameTiles

/-! Five actual bridges spanning every regrouped trace except the isolated
index four. Each witness has a complete ambient open neighborhood inside
the SAME ten-cell U0. Closed arc endpoints or sampled incidences alone
are not used as open passages. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualFiveTraceBridges
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortRootIdentifications R148FullReturnContactNormalization
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroOpenRetention
open R148ActualFirstMacroCompleteContacts R148ActualFirstMacroNineDiskTraces
open R148ActualNineDiskFrames R148ReturnColourSaturation
open R148ActualSeventhCellRegrouping R148ActualRegroupedTraceContraction
open R148SelectedTripleRootNeighborhoods R148SelectedMacroFrameTiles
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def baseHost : Fin 5 → Fin 10 := ![2,3,7,4,6]
def baseSuffix : Fin 5 → PairWord := ![[],[],[],[],[(false,false)]]
def bridgeWord (k : Fin 5) : PairWord := word (firstCutCell (baseHost k)) ++ baseSuffix k
def bridgeRoot : Fin 5 → Fin 12 := ![4,2,7,11,10]
def bridgeOther : Fin 5 → Fin 12 := ![1,7,10,9,7]
def bridgeSlot : Fin 5 → Fin 4 := ![0,0,2,0,2]
def firstColours : Fin 5 → Finset Coloured.Colour := ![Finset.univ,Finset.univ,{0,1},{0},Finset.univ]
def secondColours : Fin 5 → Finset Coloured.Colour := ![Finset.univ,Finset.univ,{0},{0},Finset.univ]

theorem all_actual_arc_families (k : Fin 5) :
    rootArcFamily (perimeterArc (bridgeRoot k) (bridgeSlot k)) = {bridgeRoot k,bridgeOther k} := by
  fin_cases k <;> decide

theorem all_excluded_colours :
    (∀ (k : Fin 5) (a b : Coloured.Colour), b ∉ firstColours k →
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId (bridgeRoot k) a b)) ∧
    (∀ (k : Fin 5) (a b : Coloured.Colour), b ∉ secondColours k →
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId (bridgeOther k) a b)) := by decide

theorem base_tile_subset (k : Fin 5) :
    wordHomeomorph (bridgeWord k) '' planeTranslate 0 ⊆ firstCutUnion :=
  (descendant_whole_tile (baseHost k) (baseSuffix k)).trans (selected_cell_subset _)

theorem first_pair_image_subset (k : Fin 5) :
    wordHomeomorph (bridgeWord k) '' retainedPair (bridgeRoot k) (firstColours k) ⊆ firstCutUnion := by
  fin_cases k
  · change wordHomeomorph (bridgeWord 0) '' retainedPair 4 Finset.univ ⊆ _
    rw [retainedPair_univ,image_union]
    exact union_subset (base_tile_subset 0)
      ((shifted_whole_tile _ 4 0 [] (by decide) (by decide)).trans (selected_cell_subset 0))
  · change wordHomeomorph (bridgeWord 1) '' retainedPair 2 Finset.univ ⊆ _
    rw [retainedPair_univ,image_union]
    exact union_subset (base_tile_subset 1)
      ((shifted_whole_tile _ 2 1 [] (by decide) (by decide)).trans (selected_cell_subset 1))
  · apply image_retainedPair_subset _ 7 {0,1} (base_tile_subset 2)
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact (shifted_return_tile _ 7 0 0 [] (by decide) (by decide)).trans (selected_cell_subset 0)
    · exact (shifted_return_tile _ 7 1 1 [] (by decide) (by decide)).trans (selected_cell_subset 1)
  · apply image_retainedPair_subset _ 11 {0} (base_tile_subset 3)
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact (shifted_return_tile _ 11 0 1 [] (by decide) (by decide)).trans (selected_cell_subset 1)
  · change wordHomeomorph (bridgeWord 4) '' retainedPair 10 Finset.univ ⊆ _
    rw [retainedPair_univ,image_union]
    exact union_subset (base_tile_subset 4)
      ((shifted_whole_tile _ 10 1 [] (by decide) (by decide)).trans (selected_cell_subset 1))

theorem second_pair_image_subset (k : Fin 5) :
    wordHomeomorph (bridgeWord k) '' retainedPair (bridgeOther k) (secondColours k) ⊆ firstCutUnion := by
  fin_cases k
  · change wordHomeomorph (bridgeWord 0) '' retainedPair 1 Finset.univ ⊆ _
    rw [retainedPair_univ,image_union]
    exact union_subset (base_tile_subset 0)
      ((shifted_whole_tile _ 1 7 [(false,false)] (by decide) (by decide)).trans (selected_cell_subset 7))
  · change wordHomeomorph (bridgeWord 1) '' retainedPair 7 Finset.univ ⊆ _
    rw [retainedPair_univ,image_union]
    exact union_subset (base_tile_subset 1)
      ((shifted_whole_tile _ 7 7 [(false,false),(true,true)] (by decide) (by decide)).trans
        (selected_cell_subset 7))
  · apply image_retainedPair_subset _ 10 {0} (base_tile_subset 2)
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact (shifted_return_tile _ 10 0 4 [] (by decide) (by decide)).trans (selected_cell_subset 4)
  · apply image_retainedPair_subset _ 9 {0} (base_tile_subset 3)
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact (shifted_return_tile _ 9 0 6 [(false,false)] (by decide) (by decide)).trans (selected_cell_subset 6)
  · change wordHomeomorph (bridgeWord 4) '' retainedPair 7 Finset.univ ⊆ _
    rw [retainedPair_univ,image_union]
    exact union_subset (base_tile_subset 4)
      ((shifted_whole_tile _ 7 8 [(true,true),(false,false)] (by decide) (by decide)).trans
        (selected_cell_subset 8))

def bridgeSource (k : Fin 5) : stablePlane := arcMiddle (bridgeRoot k) (bridgeSlot k)
def bridgePoint (k : Fin 5) : stablePlane := wordHomeomorph (bridgeWord k) (bridgeSource k)

theorem bridgeSource_roots (k : Fin 5) :
    (bridgeSource k : R4) ∈ rootContact (bridgeRoot k) ∧
      (bridgeSource k : R4) ∈ rootContact (bridgeOther k) :=
  arcMiddle_roots _ _ _ (all_actual_arc_families k)

/-- Openness is proved in the original ambient three-space, not in a nerve. -/
theorem all_five_bridges_in_same_U0 (k : Fin 5) : bridgePoint k ∈ firstMacroU0 := by
  let N := selectedTripleRegion (bridgeRoot k) (bridgeOther k) (firstColours k) (secondColours k)
  have hn : bridgeSource k ∈ N := arcMiddle_selected _ _ _ (all_actual_arc_families k)
    _ _ (all_excluded_colours.1 k) (all_excluded_colours.2 k)
  have hsub : wordHomeomorph (bridgeWord k) '' N ⊆ firstCutUnion :=
    (image_mono (selectedTripleRegion_subset _ _ _ _)).trans (by
      rw [image_union]
      exact union_subset (first_pair_image_subset k) (second_pair_image_subset k))
  have ho : IsOpen (wordHomeomorph (bridgeWord k) '' N) :=
    (wordHomeomorph (bridgeWord k)).isOpenMap _ (selectedTripleRegion_isOpen _ _ _ _)
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (ho.mem_nhds ⟨_,hn,rfl⟩) hsub)

private theorem in_original_piece (k : Fin 5) (i : Fin 9)
    (hw : frameWord i = bridgeWord k) (hr : diskRoot i = bridgeRoot k) :
    bridgePoint k ∈ diskPiece i := by
  refine ⟨bridgeSource k,?_,?_⟩
  · rw [hr]
    exact (bridgeSource_roots k).1
  · rw [diskFrame_eq_word,hw]
    rfl

def bridgeLeft : Fin 5 → Fin 7 := ![0,1,3,2,5]
def bridgeRight : Fin 5 → Fin 7 := ![3,3,2,5,6]

/-- These are actual nonempty OPEN intersections, including the formerly
unclassified links. No Boolean contact query is used as a premise. -/
theorem actual_bridge_memberships (k : Fin 5) :
    bridgePoint k ∈ reducedTrace (bridgeLeft k) ∩ reducedTrace (bridgeRight k) := by
  have hU := all_five_bridges_in_same_U0 k
  have hz := bridgeSource_roots k
  fin_cases k
  · have hN : bridgePoint 0 ∈ planeCell firstMacroNew0 :=
      shifted_whole_tile (bridgeWord 0) 4 0 [] (by decide) (by decide)
        ⟨bridgeSource 0,hz.1.2,rfl⟩
    have hO : bridgePoint 0 ∈ planeCell (firstCutCell 7) :=
      shifted_whole_tile (bridgeWord 0) 1 7 [(false,false)] (by decide) (by decide)
        ⟨bridgeSource 0,hz.2.2,rfl⟩
    have hG := seventh_old_closed_attachment_eq_group.subset ⟨Or.inl hN,hO⟩
    exact ⟨⟨in_original_piece 0 0 (by decide) rfl,hU⟩,hG,hU⟩
  · have hN : bridgePoint 1 ∈ planeCell firstMacroNew1 :=
      shifted_whole_tile (bridgeWord 1) 2 1 [] (by decide) (by decide)
        ⟨bridgeSource 1,hz.1.2,rfl⟩
    have hO : bridgePoint 1 ∈ planeCell (firstCutCell 7) :=
      shifted_whole_tile (bridgeWord 1) 7 7 [(false,false),(true,true)] (by decide) (by decide)
        ⟨bridgeSource 1,hz.2.2,rfl⟩
    have hG := seventh_old_closed_attachment_eq_group.subset ⟨Or.inr hN,hO⟩
    exact ⟨⟨in_original_piece 1 1 (by decide) rfl,hU⟩,hG,hU⟩
  · have hG : bridgePoint 2 ∈ groupClosed := groupClosed_eq_whole_root7_image.symm.subset
      ⟨bridgeSource 2,hz.1,rfl⟩
    have h10 : bridgeSource 2 ∈ shiftedColour 10 0 :=
      root_zero_colour 10 (by decide) _ hz.2
    have hO : bridgePoint 2 ∈ planeCell (firstCutCell 4) :=
      shifted_return_tile (bridgeWord 2) 10 0 4 [] (by decide) (by decide)
        ⟨bridgeSource 2,h10,rfl⟩
    have hNs := (seventh_old_closed_attachment_eq_group.symm.subset hG).1
    have hN : bridgePoint 2 ∈ planeCell firstMacroNew1 := hNs.resolve_left
      (fun h => (new0_old4_empty.subset ⟨h,hO⟩).elim)
    have h2 : bridgePoint 2 ∈ diskPiece 2 :=
      ((all_sixteen_whole_contacts 1 2).trans (whole_models_as_disks 1 2)).subset ⟨hN,hO⟩
    exact ⟨⟨hG,hU⟩,h2,hU⟩
  · have h11 : bridgeSource 3 ∈ shiftedColour 11 0 := root_zero_colour 11 (by decide) _ hz.1
    have h9 : bridgeSource 3 ∈ shiftedColour 9 0 := root_zero_colour 9 (by decide) _ hz.2
    have hN : bridgePoint 3 ∈ planeCell firstMacroNew1 :=
      shifted_return_tile (bridgeWord 3) 11 0 1 [] (by decide) (by decide) ⟨_,h11,rfl⟩
    have hO : bridgePoint 3 ∈ planeCell (firstCutCell 6) :=
      shifted_return_tile (bridgeWord 3) 9 0 6 [(false,false)] (by decide) (by decide) ⟨_,h9,rfl⟩
    have h5 : bridgePoint 3 ∈ diskPiece 5 :=
      ((all_sixteen_whole_contacts 1 4).trans (whole_models_as_disks 1 4)).subset ⟨hN,hO⟩
    exact ⟨⟨in_original_piece 3 2 (by decide) rfl,hU⟩,h5,hU⟩
  · have hN : bridgePoint 4 ∈ planeCell firstMacroNew1 :=
      shifted_whole_tile (bridgeWord 4) 10 1 [] (by decide) (by decide)
        ⟨bridgeSource 4,hz.1.2,rfl⟩
    have hO : bridgePoint 4 ∈ planeCell (firstCutCell 8) :=
      shifted_whole_tile (bridgeWord 4) 7 8 [(true,true),(false,false)] (by decide) (by decide)
        ⟨bridgeSource 4,hz.2.2,rfl⟩
    have h8 : bridgePoint 4 ∈ diskPiece 8 :=
      ((all_sixteen_whole_contacts 1 6).trans (whole_models_as_disks 1 6)).subset ⟨hN,hO⟩
    exact ⟨⟨in_original_piece 4 5 (by decide) rfl,hU⟩,h8,hU⟩

theorem actual_five_intersections_nonempty (k : Fin 5) :
    (reducedTrace (bridgeLeft k) ∩ reducedTrace (bridgeRight k)).Nonempty :=
  ⟨bridgePoint k,actual_bridge_memberships k⟩

end RauzyN4.R148ActualFiveTraceBridges

import RauzyN4.R148ActualSecondMacroReturnOpenPorts
import RauzyN4.R148ActualRootArcExclusiveNeighborhoods
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-!
The actual common arc of the two return21/1 disks is a complete three-tile
rootArc17 in the literal new0++[0,0] frame. Every strict arc point has a
genuine open three-tile neighbourhood, and all three complete image cells
lie in new0 union cut5. Thus every strict shared-arc point is retained in
any P0 containing these two actual whole cells.

The exact open intersection is an interval trace containing its entire
strict interval. It may retain either endpoint. Its real parameter set is
convex and has a constructed contraction; no collar or open-side
fundamental-group assertion is assumed. The two actual disk traces
therefore meet and their mixed open contact is path connected.

Author staging candidate: this worker has not run Lean or native tools.
-/
noncomputable section
open Set Filter Topology
open scoped Classical

namespace RauzyN4.R148ActualSecondMacroSharedArcRetention
open OriginalStopping AffineCylinderInteriors Coloured.Common ReversingZipper
open R148ActualRecursivePortRootIdentifications R148ActualRecursiveOpenDiskPorts
open R148ActualFirstMacroFourContacts R148ActualSecondMacroLiteralCells
open R148SecondReturnCarrierModels R148ActualSecondMacroReturnOpenPorts
open R148ActualRootArcExclusiveNeighborhoods

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def sharedArcBase : OriginalStopping.Blocks := secondMacroNew0 ++ [0,0]
def sharedArcOtherNew : OriginalStopping.Blocks := secondMacroNew0 ++ [1]
def sharedArcOld : OriginalStopping.Blocks := secondCutCell 5

def sharedArc : Set stablePlane := returnPortCarrier 4 ∩ returnPortCarrier 5
def sharedRootSet : Set stablePlane := Subtype.val ⁻¹' rootJointSet (rootArcFamily 17)

private theorem actual_image_planeBranch (short long : PairWord) (q : Z4)
    (S : Set stablePlane)
    (hlen : long.length = short.length + 1)
    (hshift : wordShift long = wordShift short + (integerM^[short.length]) q) :
    wordHomeomorph short '' (planeBranch q '' S) = wordHomeomorph long '' S := by
  ext x
  constructor
  · rintro ⟨z,⟨y,hy,hyz⟩,hzx⟩
    refine ⟨y,hy,?_⟩
    exact (wordHomeomorph_comp_planeBranch short long q hlen hshift y).trans
      ((congrArg (wordHomeomorph short) hyz).trans hzx)
  · rintro ⟨y,hy,hyx⟩
    exact ⟨planeBranch q y,⟨y,hy,rfl⟩,
      (wordHomeomorph_comp_planeBranch short long q hlen hshift y).symm.trans hyx⟩

theorem parent9_actual_frame :
    wordHomeomorph (word secondMacroNew0) '' planeParent 9 = returnPortCarrier 4 := by
  rw [parent9_whole_root11]
  change wordHomeomorph (word secondMacroNew0) ''
    (planeBranch 0 '' (planeBranch 0 '' planeRoot 11)) =
      wordHomeomorph (word sharedArcBase) '' planeRoot 11
  calc
    _ = wordHomeomorph (word (secondMacroNew0 ++ [0])) ''
        (planeBranch 0 '' planeRoot 11) :=
      actual_image_planeBranch (word secondMacroNew0)
        (word (secondMacroNew0 ++ [0])) 0 (planeBranch 0 '' planeRoot 11)
        (by decide) (by decide)
    _ = _ := actual_image_planeBranch (word (secondMacroNew0 ++ [0]))
      (word sharedArcBase) 0 (planeRoot 11) (by decide) (by decide)

theorem parent21_actual_frame :
    wordHomeomorph (word secondMacroNew0) '' planeParent 21 = returnPortCarrier 5 := by
  rw [parent21_whole_root10]
  change wordHomeomorph (word secondMacroNew0) ''
    (planeBranch intE0 '' (planeBranch 0 '' planeRoot 10)) =
      wordHomeomorph (word sharedArcOtherNew) '' planeRoot 10
  calc
    _ = wordHomeomorph (word secondMacroNew0 ++ [(true,true)]) ''
        (planeBranch 0 '' planeRoot 10) :=
      actual_image_planeBranch (word secondMacroNew0)
        (word secondMacroNew0 ++ [(true,true)]) intE0
        (planeBranch 0 '' planeRoot 10) (by decide) (by decide)
    _ = _ := actual_image_planeBranch (word secondMacroNew0 ++ [(true,true)])
      (word sharedArcOtherNew) 0 (planeRoot 10) (by decide) (by decide)

/-- This is exactly the original full coloured arc4 in the new0 frame. -/
theorem shared_arc_eq_actual_originalArc4_image :
    sharedArc = wordHomeomorph (word secondMacroNew0) ''
      (Subtype.val ⁻¹' ArcGeometry.originalArc 4 : Set stablePlane) := by
  rw [sharedArc,← parent9_actual_frame,← parent21_actual_frame,
    ← Set.image_inter (wordHomeomorph (word secondMacroNew0)).injective,
    parent9_inter_parent21_eq_originalArc4]

theorem shared_root_set_eq_three_tiles :
    sharedRootSet = planeTranslate 0 ∩
      (planeTranslate (rootAt 6) ∩ planeTranslate (rootAt 11)) := by
  ext x
  change (x : R4) ∈ rootJointSet (rootArcFamily 17) ↔
    (x : R4) ∈ translatedTile 0 ∧
      (x : R4) ∈ translatedTile (rootAt 6) ∧
      (x : R4) ∈ translatedTile (rootAt 11)
  rw [show rootArcFamily 17 = ({6,11} : Finset (Fin 12)) from by decide,
    rootJoint_pair_mem,translatedTile_zero]

/-- The root6 companion is the complete new0++[1] cell at the same depth. -/
theorem shared_root6_integer_certificate :
    (word sharedArcOtherNew).length = (word sharedArcBase).length ∧
    wordShift (word sharedArcOtherNew) = wordShift (word sharedArcBase) +
      (integerM^[(word sharedArcBase).length]) (rootAt 6) := by
  decide

theorem shared_root11_integer_certificate :
    (word sharedArcOld).length = (word sharedArcBase).length ∧
    wordShift (word sharedArcOld) = wordShift (word sharedArcBase) +
      (integerM^[(word sharedArcBase).length]) (rootAt 11) := by
  decide

private theorem equal_scale_companion_image
    (base other : OriginalStopping.Blocks) (r : Fin 12)
    (hl : (word other).length = (word base).length)
    (hs : wordShift (word other) = wordShift (word base) +
      (integerM^[(word base).length]) (rootAt r)) :
    wordHomeomorph (word base) '' planeTranslate (rootAt r) = planeCell other := by
  rw [← planeLatticeShift_tile (rootAt_a3 r),image_image,
    planeCell_eq_homeomorph_image other]
  exact Set.image_congr (fun z _ =>
    (wordHomeomorph_comp_planeLatticeShift _ _ _ hl hs z).symm)

theorem shared_root6_tile_image :
    wordHomeomorph (word sharedArcBase) '' planeTranslate (rootAt 6) =
      planeCell sharedArcOtherNew :=
  equal_scale_companion_image sharedArcBase sharedArcOtherNew 6
    shared_root6_integer_certificate.1 shared_root6_integer_certificate.2

theorem shared_root11_tile_image :
    wordHomeomorph (word sharedArcBase) '' planeTranslate (rootAt 11) =
      planeCell sharedArcOld :=
  equal_scale_companion_image sharedArcBase sharedArcOld 11
    shared_root11_integer_certificate.1 shared_root11_integer_certificate.2

theorem carrier4_eq_actual_cells :
    returnPortCarrier 4 = planeCell sharedArcOld ∩ planeCell sharedArcBase :=
  (equal_scale_pair_root sharedArcBase sharedArcOld 11
    shared_root11_integer_certificate.1 shared_root11_integer_certificate.2).symm

theorem carrier5_eq_actual_cells :
    returnPortCarrier 5 = planeCell sharedArcOld ∩ planeCell sharedArcOtherNew :=
  (equal_scale_pair_root sharedArcOtherNew sharedArcOld 10 (by decide) (by decide)).symm

/-- A whole-set model: the complete shared arc is the full rootArc17 image. -/
theorem shared_arc_eq_whole_root17_image :
    sharedArc = wordHomeomorph (word sharedArcBase) '' sharedRootSet := by
  rw [sharedArc,carrier4_eq_actual_cells,carrier5_eq_actual_cells,
    shared_root_set_eq_three_tiles,
    Set.image_inter (wordHomeomorph (word sharedArcBase)).injective,
    Set.image_inter (wordHomeomorph (word sharedArcBase)).injective,
    (planeCell_eq_homeomorph_image sharedArcBase).symm,
    shared_root6_tile_image,shared_root11_tile_image]
  ext x
  simp only [mem_inter_iff]
  constructor
  · intro hx
    exact ⟨hx.1.2,hx.2.2,hx.1.1⟩
  · intro hx
    exact ⟨⟨hx.2.2,hx.1⟩,⟨hx.2.2,hx.2.1⟩⟩

def sharedRootPlaneHomeomorph : ↥(perimeterPiece 11 1) ≃ₜ ↥sharedRootSet where
  toFun x := ⟨⟨(x : R4),originalTile_subset_plane (by
    simpa only [translatedTile_zero] using x.property 0 (rootFamily_zero _))⟩,x.property⟩
  invFun x := ⟨((x : stablePlane) : R4),x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def sharedRootPoint (t : Interval) : stablePlane :=
  (sharedRootPlaneHomeomorph (perimeterHomeomorph 11 1 t) : stablePlane)

@[simp] theorem sharedRootPoint_val (t : Interval) :
    (sharedRootPoint t : R4) = (perimeterHomeomorph 11 1 t : R4) := rfl

def sharedArcPoint (t : Interval) : stablePlane :=
  wordHomeomorph (word sharedArcBase) (sharedRootPoint t)

def sharedArcIntervalHomeomorph : Interval ≃ₜ ↥sharedArc :=
  (perimeterHomeomorph 11 1).trans
    (sharedRootPlaneHomeomorph.trans
      (((wordHomeomorph (word sharedArcBase)).image sharedRootSet).trans
        (Homeomorph.setCongr shared_arc_eq_whole_root17_image.symm)))

theorem sharedArcIntervalHomeomorph_value (t : Interval) :
    (sharedArcIntervalHomeomorph t : stablePlane) = sharedArcPoint t := rfl

theorem shared_arc_point_mem (t : Interval) : sharedArcPoint t ∈ sharedArc :=
  (sharedArcIntervalHomeomorph t).property

theorem shared_arc_eq_range : sharedArc = range sharedArcPoint := by
  ext x
  constructor
  · intro hx
    let y : ↥sharedArc := ⟨x,hx⟩
    refine ⟨sharedArcIntervalHomeomorph.symm y,?_⟩
    change (sharedArcIntervalHomeomorph (sharedArcIntervalHomeomorph.symm y) : stablePlane) = x
    rw [Homeomorph.apply_symm_apply]
  · rintro ⟨t,rfl⟩
    exact shared_arc_point_mem t

/-- This exclusion quantifies every original A3 translate, not a sampled list. -/
theorem strict_shared_root_point_exclusive (t : Interval)
    (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    sharedRootPoint t ∈ tripleExclusiveRegion 11 6 := by
  have hl : (perimeterHomeomorph 11 1 t : R4) ≠ perimeterVertex 11 1 := by
    intro he
    apply ht0
    exact (perimeterHomeomorph 11 1).injective
      (Subtype.ext (he.trans (perimeter_left 11 1).symm))
  have hr : (perimeterHomeomorph 11 1 t : R4) ≠
      perimeterVertex 11 (FourArcCircle.next 1) := by
    intro he
    apply ht1
    exact (perimeterHomeomorph 11 1).injective
      (Subtype.ext (he.trans (perimeter_right 11 1).symm))
  intro hh
  obtain ⟨q,hq,hq0,hq11,hq6,hxq⟩ :=
    (mem_tripleOtherCover_iff 11 6 (sharedRootPoint t : R4)).mp hh
  have hn : q ∉ rootFamily (rootArcFamily (perimeterArc 11 1)) := by
    intro hm
    rw [show rootArcFamily (perimeterArc 11 1) = ({11,6} : Finset (Fin 12))
      from by decide] at hm
    simp only [rootFamily,Finset.image_insert,Finset.image_singleton,
      Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with hz | h11 | h6
    · exact hq0 hz
    · exact hq11 h11
    · exact hq6 h6
  exact no_other_tile_of_perimeter_interior 11 1
    (perimeterHomeomorph 11 1 t).property hl hr q hq hq0 hn hxq

theorem shared_three_whole_cells_image :
    wordHomeomorph (word sharedArcBase) ''
      (planeTranslate 0 ∪ (planeTranslate (rootAt 11) ∪ planeTranslate (rootAt 6))) =
        planeCell sharedArcBase ∪ (planeCell sharedArcOld ∪ planeCell sharedArcOtherNew) := by
  rw [image_union,image_union,(planeCell_eq_homeomorph_image sharedArcBase).symm,
    shared_root11_tile_image,shared_root6_tile_image]

private theorem complete_cell_append_subset (b c : OriginalStopping.Blocks) :
    planeCell (b ++ c) ⊆ planeCell b := by
  intro x hx
  change (x : R4) ∈ cylinder (b ++ c) at hx
  change (x : R4) ∈ cylinder b
  obtain ⟨tail,hlegal,hcode⟩ := hx
  refine ⟨prefixRight (word c) tail,?_,?_⟩
  · simpa only [word_append,prefixRight_append] using hlegal
  · simpa only [word_append,prefixRight_append] using hcode

theorem shared_three_cells_subset_actual_support :
    planeCell sharedArcBase ∪ (planeCell sharedArcOld ∪ planeCell sharedArcOtherNew) ⊆
      returnPortSupport 4 := by
  rintro x (hx | hx | hx)
  · exact Or.inl (complete_cell_append_subset secondMacroNew0 [0,0] hx)
  · exact Or.inr hx
  · exact Or.inl (complete_cell_append_subset secondMacroNew0 [1] hx)

/-- Every strict point of the ENTIRE common arc is retained in the actual open cut. -/
theorem strict_shared_arc_retained (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) (t : Interval)
    (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    sharedArcPoint t ∈ interior P0 := by
  have hi : sharedRootPoint t ∈ interior
      (planeTranslate 0 ∪ (planeTranslate (rootAt 11) ∪ planeTranslate (rootAt 6))) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((tripleExclusiveRegion_isOpen 11 6).mem_nhds
        (strict_shared_root_point_exclusive t ht0 ht1))
      (tripleExclusiveRegion_subset_three 11 6))
  have hp : sharedArcPoint t ∈ wordHomeomorph (word sharedArcBase) ''
      interior (planeTranslate 0 ∪
        (planeTranslate (rootAt 11) ∪ planeTranslate (rootAt 6))) := ⟨_,hi,rfl⟩
  rw [(wordHomeomorph (word sharedArcBase)).image_interior,
    shared_three_whole_cells_image] at hp
  exact interior_mono (shared_three_cells_subset_actual_support.trans hP0) hp

def strictSharedArc : Set stablePlane :=
  sharedArcPoint '' {t : Interval | t ≠ leftEnd ∧ t ≠ rightEnd}

def sharedArcOpenTrace (P0 : Set stablePlane) : Set stablePlane :=
  sharedArc ∩ interior P0

/-- Only the two genuine endpoints can be absent from the open common arc. -/
theorem shared_open_arc_eq_strict_arc_and_retained_endpoints (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) :
    sharedArcOpenTrace P0 = strictSharedArc ∪
      ({sharedArcPoint leftEnd,sharedArcPoint rightEnd} ∩ interior P0) := by
  ext x
  constructor
  · rintro ⟨hx,hxP⟩
    rw [shared_arc_eq_range] at hx
    obtain ⟨t,rfl⟩ := hx
    by_cases hl : t = leftEnd
    · subst t
      exact Or.inr ⟨by simp,hxP⟩
    by_cases hr : t = rightEnd
    · subst t
      exact Or.inr ⟨by simp,hxP⟩
    exact Or.inl ⟨t,⟨hl,hr⟩,rfl⟩
  · rintro (hx | ⟨he,hxP⟩)
    · obtain ⟨t,ht,rfl⟩ := hx
      exact ⟨shared_arc_point_mem t,strict_shared_arc_retained P0 hP0 t ht.1 ht.2⟩
    · simp only [mem_insert_iff,mem_singleton_iff] at he
      rcases he with rfl | rfl
      · exact ⟨shared_arc_point_mem leftEnd,hxP⟩
      · exact ⟨shared_arc_point_mem rightEnd,hxP⟩

def sharedIntervalTrace (P0 : Set stablePlane) : Set Interval :=
  {t | sharedArcPoint t ∈ interior P0}

def sharedRealTrace (P0 : Set stablePlane) : Set ℝ :=
  Subtype.val '' sharedIntervalTrace P0

theorem shared_real_trace_subset_interval (P0 : Set stablePlane) :
    sharedRealTrace P0 ⊆ Icc (0 : ℝ) 1 := by
  rintro x ⟨t,_,rfl⟩
  exact t.property

theorem strict_interval_subset_real_trace (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) : Ioo (0 : ℝ) 1 ⊆ sharedRealTrace P0 := by
  intro s hs
  let t : Interval := ⟨s,⟨hs.1.le,hs.2.le⟩⟩
  have ht0 : t ≠ leftEnd := by
    intro he
    have hv := congrArg (fun u : Interval => (u : ℝ)) he
    change s = 0 at hv
    linarith [hs.1]
  have ht1 : t ≠ rightEnd := by
    intro he
    have hv := congrArg (fun u : Interval => (u : ℝ)) he
    change s = 1 at hv
    linarith [hs.2]
  exact ⟨t,strict_shared_arc_retained P0 hP0 t ht0 ht1,rfl⟩

/-- No arbitrary open subset of an arc is declared convex: the entire strict
interval was proved retained in the actual geometry above. -/
theorem shared_real_trace_convex (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) : Convex ℝ (sharedRealTrace P0) := by
  apply convex_iff_ordConnected.mpr
  have h := ordConnected_inter_Icc_of_subset (strict_interval_subset_real_trace P0 hP0)
  rwa [inter_eq_left.mpr (shared_real_trace_subset_interval P0)] at h

def sharedIntervalRealHomeomorph (P0 : Set stablePlane) :
    ↥(sharedIntervalTrace P0) ≃ₜ ↥(sharedRealTrace P0) where
  toFun t := ⟨((t : Interval) : ℝ),⟨(t : Interval),t.property,rfl⟩⟩
  invFun s := ⟨⟨(s : ℝ),shared_real_trace_subset_interval P0 s.property⟩,by
    obtain ⟨t,ht,he⟩ := s.property
    have ht' : t = (⟨(s : ℝ),shared_real_trace_subset_interval P0 s.property⟩ : Interval) :=
      Subtype.ext he
    simpa only [← ht'] using ht⟩
  left_inv t := rfl
  right_inv s := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Coordinates preserve every point of the full actual open intersection. -/
def sharedIntervalTraceHomeomorph (P0 : Set stablePlane) :
    ↥(sharedIntervalTrace P0) ≃ₜ ↥(sharedArcOpenTrace P0) where
  toFun t := ⟨sharedArcPoint (t : Interval),⟨shared_arc_point_mem _,t.property⟩⟩
  invFun x := ⟨sharedArcIntervalHomeomorph.symm ⟨(x : stablePlane),x.property.1⟩,by
    change (sharedArcIntervalHomeomorph
      (sharedArcIntervalHomeomorph.symm ⟨(x : stablePlane),x.property.1⟩) : stablePlane) ∈
        interior P0
    simpa only [Homeomorph.apply_symm_apply] using x.property.2⟩
  left_inv t := by
    apply Subtype.ext
    exact sharedArcIntervalHomeomorph.symm_apply_apply (t : Interval)
  right_inv x := by
    apply Subtype.ext
    exact congrArg (fun y : ↥sharedArc => (y : stablePlane))
      (sharedArcIntervalHomeomorph.apply_symm_apply ⟨(x : stablePlane),x.property.1⟩)
  continuous_toFun :=
    (continuous_subtype_val.comp
      (sharedArcIntervalHomeomorph.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (sharedArcIntervalHomeomorph.symm.continuous.comp
    (continuous_subtype_val.subtype_mk (fun x => x.property.1))).subtype_mk _

def sharedRealTraceHomeomorph (P0 : Set stablePlane) :
    ↥(sharedRealTrace P0) ≃ₜ ↥(sharedArcOpenTrace P0) :=
  (sharedIntervalRealHomeomorph P0).symm.trans (sharedIntervalTraceHomeomorph P0)

def sharedRealTraceCentre (P0 : Set stablePlane) (hP0 : returnPortSupport 4 ⊆ P0) :
    ↥(sharedRealTrace P0) :=
  ⟨1/2,strict_interval_subset_real_trace P0 hP0 (by constructor <;> norm_num)⟩

/-- The real interval trace contracts linearly to its actual midpoint. -/
def sharedRealTraceContraction (P0 : Set stablePlane) (hP0 : returnPortSupport 4 ⊆ P0) :
    (ContinuousMap.id ↥(sharedRealTrace P0)).Homotopy
      (ContinuousMap.const _ (sharedRealTraceCentre P0 hP0)) where
  toFun tx := ⟨(1 - (tx.1 : ℝ)) * (tx.2 : ℝ) + (tx.1 : ℝ) * (1/2),by
    simpa only [smul_eq_mul,sharedRealTraceCentre] using
      (shared_real_trace_convex P0 hP0) tx.2.property
        (sharedRealTraceCentre P0 hP0).property
        (sub_nonneg.mpr tx.1.property.2) tx.1.property.1 (sub_add_cancel 1 (tx.1 : ℝ))⟩
  continuous_toFun := by fun_prop
  map_zero_left := by
    intro x
    apply Subtype.ext
    change (1 - (0 : ℝ)) * (x : ℝ) + (0 : ℝ) * (1/2) = (x : ℝ)
    ring
  map_one_left := by
    intro x
    apply Subtype.ext
    change (1 - (1 : ℝ)) * (x : ℝ) + (1 : ℝ) * (1/2) = (1/2 : ℝ)
    ring

def sharedArcTraceCentre (P0 : Set stablePlane) (hP0 : returnPortSupport 4 ⊆ P0) :
    ↥(sharedArcOpenTrace P0) :=
  sharedRealTraceHomeomorph P0 (sharedRealTraceCentre P0 hP0)

/-- A constructed contraction of the full actual open common arc. -/
def sharedArcTraceContraction (P0 : Set stablePlane) (hP0 : returnPortSupport 4 ⊆ P0) :
    (ContinuousMap.id ↥(sharedArcOpenTrace P0)).Homotopy
      (ContinuousMap.const _ (sharedArcTraceCentre P0 hP0)) := by
  let e := sharedRealTraceHomeomorph P0
  let H := sharedRealTraceContraction P0 hP0
  refine {
    toFun := fun tx => e (H (tx.1,e.symm tx.2))
    continuous_toFun := e.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
    map_zero_left := ?_
    map_one_left := ?_ }
  · intro x
    exact (congrArg e (H.map_zero_left (e.symm x))).trans (e.apply_symm_apply x)
  · intro x
    exact congrArg e (H.map_one_left (e.symm x))

theorem shared_arc_open_trace_contractible (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) : ContractibleSpace ↥(sharedArcOpenTrace P0) :=
  (contractible_iff_id_nullhomotopic ↥(sharedArcOpenTrace P0)).mpr
    ⟨sharedArcTraceCentre P0 hP0,⟨sharedArcTraceContraction P0 hP0⟩⟩

theorem shared_arc_open_trace_isPathConnected (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) : IsPathConnected (sharedArcOpenTrace P0) := by
  letI := shared_arc_open_trace_contractible P0 hP0
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem actual_two_trace_intersection_eq_shared_open_arc (P0 : Set stablePlane) :
    returnOpenPort 4 P0 ∩ returnOpenPort 5 P0 = sharedArcOpenTrace P0 := by
  ext x
  change ((x ∈ returnPortCarrier 4 ∧ x ∈ interior P0) ∧
    (x ∈ returnPortCarrier 5 ∧ x ∈ interior P0)) ↔
      ((x ∈ returnPortCarrier 4 ∧ x ∈ returnPortCarrier 5) ∧ x ∈ interior P0)
  constructor
  · intro hx
    exact ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2⟩
  · intro hx
    exact ⟨⟨hx.1.1,hx.2⟩,⟨hx.1.2,hx.2⟩⟩

theorem mixed21_one_actual_open_contact_isPathConnected (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) : IsPathConnected (mixed21OneOpenPort P0) := by
  rw [mixed21_one_open_port_eq_two_traces]
  apply (return_open_port_isPathConnected 4 P0 hP0).union
    (return_open_port_isPathConnected 5 P0 hP0)
  rw [actual_two_trace_intersection_eq_shared_open_arc]
  exact (shared_arc_open_trace_isPathConnected P0 hP0).nonempty

theorem literal_shared_arc_open_trace_contractible :
    ContractibleSpace ↥(sharedArcOpenTrace secondCutUnion) :=
  shared_arc_open_trace_contractible secondCutUnion (return_port_support_subset_literal 4)

theorem literal_mixed21_one_open_contact_isPathConnected :
    IsPathConnected (mixed21OneOpenPort secondCutUnion) :=
  mixed21_one_actual_open_contact_isPathConnected secondCutUnion
    (return_port_support_subset_literal 4)

theorem whole63_shared_arc_open_trace_contractible :
    ContractibleSpace ↥(sharedArcOpenTrace secondWholePredecessorUnion) :=
  shared_arc_open_trace_contractible secondWholePredecessorUnion
    ((return_port_support_subset_literal 4).trans second_cut_union_subset_whole_predecessor_union)

theorem whole63_mixed21_one_open_contact_isPathConnected :
    IsPathConnected (mixed21OneOpenPort secondWholePredecessorUnion) :=
  mixed21_one_actual_open_contact_isPathConnected secondWholePredecessorUnion
    ((return_port_support_subset_literal 4).trans second_cut_union_subset_whole_predecessor_union)

end RauzyN4.R148ActualSecondMacroSharedArcRetention

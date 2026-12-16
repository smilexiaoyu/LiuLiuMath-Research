import RauzyN4.R148ActualRootArcExclusiveNeighborhoods
import RauzyN4.R148ActualRecursivePortIntersections
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-!
UNVERIFIED_BY_NATIVE_WORKER

Actual strict-arc retention in the recursive open port.  The whole third
translated tiles are bound to complete stopping cells in the SAME affine
coordinates.  The root5 tile is the complete B0100 alias; it is not replaced
by its colour0 subpiece.  Where an unequal-depth tile needs colour0, the
actual whole-root rank exclusions give a genuine OPEN colour neighbourhood.

The three nontrivial pair cuts retain their entire strict parameter interval.
Their two endpoints may be retained or omitted.  This proves path connectivity
and at most one connected component of each literal cut, including every
same-level g iterate.  No closed-arc counting, inverse invariance of G,
full-port simple connectivity, or loop-generation statement is used.
-/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace RauzyN4.R148ActualRecursivePortArcRetentions
open ReversingZipper OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortInvariance
open R148ActualRecursivePortRootIdentifications
open R148ActualRecursiveOpenDiskPorts R148ActualRecursiveOpenPortGeometry
open R148ActualRecursivePortIntersections
open R148ActualRootArcExclusiveNeighborhoods

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 100000

local notation "PortG" => RauzyN4.R148ActualRecursivePortAffine.G

/- These compare ambient maps on EVERY stable-plane point. -/
theorem b0110_frame_root5 (x : stablePlane) :
    wordHomeomorph (word (bBlocks ++ [0,1,0])) x =
      b0110Map (planeLatticeShift (rootAt 5) x) :=
  wordHomeomorph_comp_planeLatticeShift
    (word b0110Blocks) (word (bBlocks ++ [0,1,0])) (rootAt 5)
    (by decide) (by decide) x

theorem b0110_frame_root9 (x : stablePlane) :
    wordHomeomorph (word (bBlocks ++ [3])) x =
      b0110Map (planeLatticeShift (rootAt 9) x) :=
  wordHomeomorph_comp_planeLatticeShift
    (word b0110Blocks) (word (bBlocks ++ [3])) (rootAt 9)
    (by decide) (by decide) x

/-- An equality of ENTIRE closed carriers, not a pointwise sample or a
colour-restricted inclusion. -/
theorem b0110_whole_root5_tile_eq :
    b0110Map '' planeTranslate (rootAt 5) =
      planeCell (bBlocks ++ [0,1,0]) := by
  rw [← planeLatticeShift_tile (rootAt_a3 5),Set.image_image,
    planeCell_eq_homeomorph_image]
  congr 1
  funext x
  exact (b0110_frame_root5 x).symm

theorem b0110_whole_root9_tile_eq :
    b0110Map '' planeTranslate (rootAt 9) = planeCell (bBlocks ++ [3]) := by
  rw [← planeLatticeShift_tile (rootAt_a3 9),Set.image_image,
    planeCell_eq_homeomorph_image]
  congr 1
  funext x
  exact (b0110_frame_root9 x).symm

private theorem a0_cell_subset_A : planeCell a0Blocks ⊆ A :=
  R148ActualCofinalStoppingCores.planeCell_append_subset aBlocks [0]

private theorem a110_cell_subset_A : planeCell a110Blocks ⊆ A :=
  R148ActualCofinalStoppingCores.planeCell_append_subset aBlocks [2]

private theorem b0110_cell_subset_B : planeCell b0110Blocks ⊆ B :=
  R148ActualCofinalStoppingCores.planeCell_append_subset bBlocks [0,2]

private theorem word_cell_point (blocks : OriginalStopping.Blocks)
    {x : stablePlane} (hx : x ∈ planeTranslate 0) :
    wordHomeomorph (word blocks) x ∈ planeCell blocks := by
  rw [planeCell_eq_homeomorph_image]
  exact ⟨x,hx,rfl⟩

/-- The COMPLETE shifted root5 tile, with all four return colours, lies in B. -/
theorem b0110_whole_root5_tile_subset :
    b0110Map '' planeTranslate (rootAt 5) ⊆ B := by
  rw [b0110_whole_root5_tile_eq]
  exact R148ActualCofinalStoppingCores.planeCell_append_subset
    bBlocks [0,1,0]

/-- The COMPLETE shifted root9 tile is the actual B1110 cell. -/
theorem b0110_whole_root9_tile_subset :
    b0110Map '' planeTranslate (rootAt 9) ⊆ B := by
  rw [b0110_whole_root9_tile_eq]
  exact R148ActualCofinalStoppingCores.planeCell_append_subset
    bBlocks [3]

private theorem tile_zero_of_not_nonzeroColours {x : R4}
    (hx : x ∈ originalTile) (hnot : x ∉ nonzeroColours) :
    x ∈ Coloured.tile 0 := by
  rw [← Coloured.tiles_cover] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  fin_cases i
  · exact hi
  · exact (hnot (mem_iUnion.mpr ⟨(0 : Fin 3),hi⟩)).elim
  · exact (hnot (mem_iUnion.mpr ⟨(1 : Fin 3),hi⟩)).elim
  · exact (hnot (mem_iUnion.mpr ⟨(2 : Fin 3),hi⟩)).elim

private theorem shifted_zero_point_representation (r : Fin 12)
    (y : stablePlane)
    (hy : (y : R4)-latticeVec (rootAt r) ∈ Coloured.tile 0) :
    ∃ z : stablePlane, z ∈ planeTranslate 0 ∧
      y = planeLatticeShift (rootAt r) (planeBranch 0 z) := by
  obtain ⟨z,hz,he⟩ := hy
  let zp : stablePlane := ⟨z,originalTile_subset_plane hz⟩
  refine ⟨zp,?_,?_⟩
  · simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hz
  · apply Subtype.ext
    change (y : R4) = proj (rootAt r) + (proj 0 + H z)
    rw [proj_zero,zero_add,proj_on_a3 (rootAt_a3 r)]
    change H z = (y : R4)-latticeVec (rootAt r) at he
    rw [he]
    abel

private theorem b0110_zero_tile10_point {x : stablePlane}
    (hx : (x : R4)-latticeVec (rootAt 10) ∈ Coloured.tile 0) :
    b0110Map x ∈ A := by
  obtain ⟨z,hz,rfl⟩ := shifted_zero_point_representation 10 x hx
  change wordHomeomorph (word b0110Blocks) _ ∈ A
  rw [b0110_shifted_root10_zero_frame]
  have hz1 : wordHomeomorph (word [1]) z ∈ planeTranslate 0 :=
    planeCylinder_subset_tile _ ((wordHomeomorph_image_tile _).subset ⟨z,hz,rfl⟩)
  exact a0_cell_subset_A (word_cell_point _ hz1)

private theorem b0110_zero_tile11_point {x : stablePlane}
    (hx : (x : R4)-latticeVec (rootAt 11) ∈ Coloured.tile 0) :
    b0110Map x ∈ A := by
  obtain ⟨z,hz,rfl⟩ := shifted_zero_point_representation 11 x hx
  change wordHomeomorph (word b0110Blocks) _ ∈ A
  rw [b0110_shifted_root11_zero_frame]
  exact a110_cell_subset_A (word_cell_point _ hz)

/-- The obstruction is closed, so its complement is a genuine ambient
open neighbourhood.  It does not assert that a contraction stays in a tube. -/
def shiftedZeroColourRegion (r : Fin 12) : Set stablePlane :=
  {x | (x : R4)-latticeVec (rootAt r) ∉ nonzeroColours}

theorem shiftedZeroColourRegion_isOpen (r : Fin 12) :
    IsOpen (shiftedZeroColourRegion r) :=
  nonzeroColours_isClosed.isOpen_compl.preimage
    (continuous_subtype_val.sub continuous_const)

private theorem rootArcPoint_mem_root (i : Fin 24) (r : Fin 12)
    (hr : r ∈ rootArcFamily i) (t : Interval) :
    (rootArcStablePoint i t : R4) ∈ rootContact r := by
  refine ⟨?_,?_⟩
  · simpa only [rootArcStablePoint_val, translatedTile_zero] using
      (rootArcHomeomorph i t).property 0 (rootFamily_zero _)
  · exact (rootArcHomeomorph i t).property (rootAt r)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r,hr,rfl⟩))

private theorem rootArcPoint_mem_zeroColour10 (i : Fin 24)
    (hr : (10 : Fin 12) ∈ rootArcFamily i) (t : Interval) :
    rootArcStablePoint i t ∈ shiftedZeroColourRegion 10 :=
  root10_shift_avoids_nonzeroColours
    ⟨(rootArcStablePoint i t : R4),rootArcPoint_mem_root i 10 hr t⟩

private theorem rootArcPoint_mem_zeroColour11 (i : Fin 24)
    (hr : (11 : Fin 12) ∈ rootArcFamily i) (t : Interval) :
    rootArcStablePoint i t ∈ shiftedZeroColourRegion 11 :=
  root11_shift_avoids_nonzeroColours
    ⟨(rootArcStablePoint i t : R4),rootArcPoint_mem_root i 11 hr t⟩

private theorem image_neighborhood_mem_interior
    (e : stablePlane ≃ₜ stablePlane) {N : Set stablePlane} {x : stablePlane}
    (hN : IsOpen N) (hx : x ∈ N) (hsub : e '' N ⊆ A ∪ B) :
    e x ∈ interior (A ∪ B) := by
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((e.isOpenMap N hN).mem_nhds ⟨x,hx,rfl⟩) hsub)

/- The C-frame requires no colour restriction: ALL three whole tiles
are A0, B010, and B110. -/
theorem a0_arc21_strict_mem_open_union {t : Interval}
    (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    a0Map (rootArcStablePoint 21 t) ∈ interior (A ∪ B) := by
  obtain ⟨N,hN,hxN,hsub⟩ := actual_arc21_triple_neighborhood ht0 ht1
  apply image_neighborhood_mem_interior a0Map hN hxN
  rintro y ⟨x,hx,rfl⟩
  rcases hsub hx with hx0 | hx9 | hx10
  · exact Or.inl (a0_cell_subset_A (word_cell_point _ hx0))
  · rw [← planeLatticeShift_tile (rootAt_a3 9)] at hx9
    obtain ⟨z,hz,rfl⟩ := hx9
    change wordHomeomorph (word a0Blocks) _ ∈ A ∪ B
    rw [← a0_frame_root9]
    exact Or.inr (R148ActualCofinalStoppingCores.planeCell_append_subset
      bBlocks [0,1] (word_cell_point _ hz))
  · rw [← planeLatticeShift_tile (rootAt_a3 10)] at hx10
    obtain ⟨z,hz,rfl⟩ := hx10
    change wordHomeomorph (word a0Blocks) _ ∈ A ∪ B
    rw [← a0_frame_root10]
    exact Or.inr (R148ActualCofinalStoppingCores.planeCell_append_subset
      bBlocks [2] (word_cell_point _ hz))

/- In the E-frame the root5 tile is kept WHOLE.  Only root10 needs the
actual open colour-zero localization. -/
theorem b0110_arc15_strict_mem_open_union {t : Interval}
    (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    b0110Map (rootArcStablePoint 15 t) ∈ interior (A ∪ B) := by
  obtain ⟨N,hN,hxN,hsub⟩ := actual_arc15_triple_neighborhood ht0 ht1
  apply image_neighborhood_mem_interior b0110Map
    (hN.inter (shiftedZeroColourRegion_isOpen 10))
    ⟨hxN,rootArcPoint_mem_zeroColour10 15 (by decide) t⟩
  rintro y ⟨x,⟨hxN,hxc⟩,rfl⟩
  rcases hsub hxN with hx0 | hx5 | hx10
  · exact Or.inr (b0110_cell_subset_B (word_cell_point _ hx0))
  · exact Or.inr (b0110_whole_root5_tile_subset ⟨x,hx5,rfl⟩)
  · exact Or.inl (b0110_zero_tile10_point
      (tile_zero_of_not_nonzeroColours hx10 hxc))

theorem b0110_arc21_strict_mem_open_union {t : Interval}
    (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    b0110Map (rootArcStablePoint 21 t) ∈ interior (A ∪ B) := by
  obtain ⟨N,hN,hxN,hsub⟩ := actual_arc21_triple_neighborhood ht0 ht1
  apply image_neighborhood_mem_interior b0110Map
    (hN.inter (shiftedZeroColourRegion_isOpen 10))
    ⟨hxN,rootArcPoint_mem_zeroColour10 21 (by decide) t⟩
  rintro y ⟨x,⟨hxN,hxc⟩,rfl⟩
  rcases hsub hxN with hx0 | hx9 | hx10
  · exact Or.inr (b0110_cell_subset_B (word_cell_point _ hx0))
  · exact Or.inr (b0110_whole_root9_tile_subset ⟨x,hx9,rfl⟩)
  · exact Or.inl (b0110_zero_tile10_point
      (tile_zero_of_not_nonzeroColours hx10 hxc))

theorem b0110_arc22_strict_mem_open_union {t : Interval}
    (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    b0110Map (rootArcStablePoint 22 t) ∈ interior (A ∪ B) := by
  obtain ⟨N,hN,hxN,hsub⟩ := actual_arc22_triple_neighborhood ht0 ht1
  apply image_neighborhood_mem_interior b0110Map
    (hN.inter (shiftedZeroColourRegion_isOpen 11))
    ⟨hxN,rootArcPoint_mem_zeroColour11 22 (by decide) t⟩
  rintro y ⟨x,⟨hxN,hxc⟩,rfl⟩
  rcases hsub hxN with hx0 | hx9 | hx11
  · exact Or.inr (b0110_cell_subset_B (word_cell_point _ hx0))
  · exact Or.inr (b0110_whole_root9_tile_subset ⟨x,hx9,rfl⟩)
  · exact Or.inl (b0110_zero_tile11_point
      (tile_zero_of_not_nonzeroColours hx11 hxc))

theorem b0110_arc23_strict_mem_open_union {t : Interval}
    (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    b0110Map (rootArcStablePoint 23 t) ∈ interior (A ∪ B) := by
  obtain ⟨N,hN,hxN,hsub⟩ := actual_arc23_triple_neighborhood ht0 ht1
  apply image_neighborhood_mem_interior b0110Map
    ((hN.inter (shiftedZeroColourRegion_isOpen 10)).inter
      (shiftedZeroColourRegion_isOpen 11))
    ⟨⟨hxN,rootArcPoint_mem_zeroColour10 23 (by decide) t⟩,
      rootArcPoint_mem_zeroColour11 23 (by decide) t⟩
  rintro y ⟨x,⟨⟨hxN,hxc10⟩,hxc11⟩,rfl⟩
  rcases hsub hxN with hx0 | hx10 | hx11
  · exact Or.inr (b0110_cell_subset_B (word_cell_point _ hx0))
  · exact Or.inl (b0110_zero_tile10_point
      (tile_zero_of_not_nonzeroColours hx10 hxc10))
  · exact Or.inl (b0110_zero_tile11_point
      (tile_zero_of_not_nonzeroColours hx11 hxc11))

/- Exact full arc parametrizations. -/
def mappedRootArc (e : stablePlane ≃ₜ stablePlane) (i : Fin 24)
    (t : Interval) : stablePlane := e (rootArcStablePoint i t)

theorem mappedRootArc_continuous (e : stablePlane ≃ₜ stablePlane) (i : Fin 24) :
    Continuous (mappedRootArc e i) := by
  apply e.continuous.comp
  exact (continuous_subtype_val.comp (rootArcHomeomorph i).continuous).subtype_mk _

theorem mappedRootArc_range (e : stablePlane ≃ₜ stablePlane) (i : Fin 24) :
    range (mappedRootArc e i) = e '' planeRootJoint (rootArcFamily i) := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨rootArcStablePoint i t,(rootArcHomeomorph i t).property,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨t,ht⟩ := (rootArcHomeomorph i).surjective ⟨(y : R4),hy⟩
    have hv : (rootArcHomeomorph i t : R4) = (y : R4) :=
      congrArg (fun z : ↥(rootJointSet (rootArcFamily i)) => (z : R4)) ht
    refine ⟨t,congrArg e (Subtype.ext ?_)⟩
    simpa only [rootArcStablePoint_val] using hv

theorem a0_arc21_range : range (mappedRootArc a0Map 21) = D1 ∩ D4 := by
  rw [mappedRootArc_range,D1_inter_D4_whole]
  rfl

theorem b0110_arc15_range : range (mappedRootArc b0110Map 15) = D1 ∩ D2 := by
  rw [mappedRootArc_range,D1_inter_D2_whole]
  rfl

theorem b0110_arc23_range : range (mappedRootArc b0110Map 23) = D2 ∩ D3 := by
  rw [mappedRootArc_range,D2_inter_D3_whole]
  rfl

theorem a0_arc21_strict_mem_open_port {t : Interval}
    (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    mappedRootArc a0Map 21 t ∈ PortG := by
  have hx : mappedRootArc a0Map 21 t ∈ D1 ∩ D4 := by
    rw [← a0_arc21_range]
    exact ⟨t,rfl⟩
  exact ⟨D1_subset_F hx.1,a0_arc21_strict_mem_open_union ht0 ht1⟩

theorem b0110_arc15_strict_mem_open_port {t : Interval}
    (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    mappedRootArc b0110Map 15 t ∈ PortG := by
  have hx : mappedRootArc b0110Map 15 t ∈ D1 ∩ D2 := by
    rw [← b0110_arc15_range]
    exact ⟨t,rfl⟩
  exact ⟨D1_subset_F hx.1,b0110_arc15_strict_mem_open_union ht0 ht1⟩

theorem b0110_arc23_strict_mem_open_port {t : Interval}
    (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    mappedRootArc b0110Map 23 t ∈ PortG := by
  have hx : mappedRootArc b0110Map 23 t ∈ D2 ∩ D3 := by
    rw [← b0110_arc23_range]
    exact ⟨t,rfl⟩
  exact ⟨D2_subset_F hx.1,b0110_arc23_strict_mem_open_union ht0 ht1⟩

/- A relative-open subset of the actual closed parameter interval which
contains EVERY strict parameter is path connected, including any retained
endpoints.  This lemma is proved here; it is not a geometric input. -/
private def strictParameters : Set Interval :=
  Subtype.val ⁻¹' Ioo (0 : ℝ) 1

private theorem strictParameters_pathConnected : IsPathConnected strictParameters :=
  ((convex_Ioo (0 : ℝ) 1).isPathConnected
    ⟨(1/2 : ℝ),by constructor <;> norm_num⟩).preimage_coe
      (Ioo_subset_Icc_self)

private theorem strictParameters_dense : Dense strictParameters := by
  apply Subtype.dense_iff.mpr
  have him : (Subtype.val '' strictParameters : Set ℝ) = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro ht
      exact ⟨⟨t,le_of_lt ht.1,le_of_lt ht.2⟩,ht,rfl⟩
  rw [him,closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]

private theorem open_parameter_set_pathConnected
    (U : Set Interval) (hU : IsOpen U) (hstrict : strictParameters ⊆ U) :
    IsPathConnected U := by
  letI : LocallyPathConnectedSpace Interval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let mid : Interval := ⟨1/2,by constructor <;> norm_num⟩
  have hm : mid ∈ strictParameters := by
    change 0 < (1/2 : ℝ) ∧ (1/2 : ℝ) < 1
    constructor <;> norm_num
  refine ⟨mid,hstrict hm,?_⟩
  intro t ht
  have hcl : t ∈ closure strictParameters := by
    rw [strictParameters_dense.closure_eq]
    exact mem_univ _
  exact (join_from_closure_in_open hU strictParameters_pathConnected hstrict
    hcl ht hm).symm

private theorem strictParameters_nonendpoint {t : Interval}
    (ht : t ∈ strictParameters) : t ≠ leftEnd ∧ t ≠ rightEnd := by
  constructor
  · intro he
    have hh := ht.1
    rw [he] at hh
    norm_num [leftEnd] at hh
  · intro he
    have hh := ht.2
    rw [he] at hh
    norm_num [rightEnd] at hh

private theorem cut_arc_pathConnected (f : Interval → stablePlane)
    (hf : Continuous f) (hF : range f ⊆ F)
    (hstrict : ∀ t : Interval, t ≠ leftEnd → t ≠ rightEnd → f t ∈ PortG) :
    IsPathConnected (range f ∩ PortG) := by
  let U : Set Interval := f ⁻¹' interior (A ∪ B)
  have hU : IsOpen U := isOpen_interior.preimage hf
  have hstrictU : strictParameters ⊆ U := by
    intro t ht
    obtain ⟨h0,h1⟩ := strictParameters_nonendpoint ht
    exact (hstrict t h0 h1).2
  have him : f '' U = range f ∩ PortG := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,rfl⟩,hF ⟨t,rfl⟩,ht⟩
    · rintro ⟨⟨t,rfl⟩,hxG⟩
      exact ⟨t,hxG.2,rfl⟩
  rw [← him]
  exact (open_parameter_set_pathConnected U hU hstrictU).image hf

theorem D1_D2_open_cut_isPathConnected : IsPathConnected ((D1 ∩ D2) ∩ PortG) := by
  rw [← b0110_arc15_range]
  apply cut_arc_pathConnected _ (mappedRootArc_continuous _ _)
  · rw [b0110_arc15_range]
    exact Set.inter_subset_left.trans D1_subset_F
  · intro t h0 h1
    exact b0110_arc15_strict_mem_open_port h0 h1

theorem D1_D4_open_cut_isPathConnected : IsPathConnected ((D1 ∩ D4) ∩ PortG) := by
  rw [← a0_arc21_range]
  apply cut_arc_pathConnected _ (mappedRootArc_continuous _ _)
  · rw [a0_arc21_range]
    exact Set.inter_subset_left.trans D1_subset_F
  · intro t h0 h1
    exact a0_arc21_strict_mem_open_port h0 h1

theorem D2_D3_open_cut_isPathConnected : IsPathConnected ((D2 ∩ D3) ∩ PortG) := by
  rw [← b0110_arc23_range]
  apply cut_arc_pathConnected _ (mappedRootArc_continuous _ _)
  · rw [b0110_arc23_range]
    exact Set.inter_subset_left.trans D2_subset_F
  · intro t h0 h1
    exact b0110_arc23_strict_mem_open_port h0 h1

/- All same-level iterates keep the whole strict image by the proved
FORWARD invariance of G.  Extra retained endpoints cause no splitting. -/
def iteratedMappedRootArc (j : ℕ) (e : stablePlane ≃ₜ stablePlane)
    (i : Fin 24) (t : Interval) : stablePlane := (g^[j]) (mappedRootArc e i t)

private theorem iteratedMappedRootArc_range (j : ℕ)
    (e : stablePlane ≃ₜ stablePlane) (i : Fin 24) :
    range (iteratedMappedRootArc j e i) = (g^[j]) '' range (mappedRootArc e i) := by
  change range ((g^[j]) ∘ mappedRootArc e i) = _
  exact Set.range_comp _ _

private theorem iterated_cut_arc_pathConnected (j : ℕ)
    (e : stablePlane ≃ₜ stablePlane) (i : Fin 24)
    (hF : range (mappedRootArc e i) ⊆ F)
    (hstrict : ∀ t : Interval, t ≠ leftEnd → t ≠ rightEnd →
      mappedRootArc e i t ∈ PortG) :
    IsPathConnected (((g^[j]) '' range (mappedRootArc e i)) ∩ PortG) := by
  rw [← iteratedMappedRootArc_range]
  apply cut_arc_pathConnected _
    ((g.continuous.iterate j).comp (mappedRootArc_continuous e i))
  · change range (iteratedMappedRootArc j e i) ⊆ F
    rw [iteratedMappedRootArc_range]
    exact iterate_image_subset_F_of_subset hF j
  · intro t h0 h1
    exact iterate_image_open_port_subset j
      ⟨mappedRootArc e i t,hstrict t h0 h1,rfl⟩

theorem iterated_D1_D2_open_cut_isPathConnected (j : ℕ) :
    IsPathConnected (((g^[j]) '' (D1 ∩ D2)) ∩ PortG) := by
  rw [← b0110_arc15_range]
  apply iterated_cut_arc_pathConnected
  · rw [b0110_arc15_range]
    exact Set.inter_subset_left.trans D1_subset_F
  · intro t h0 h1
    exact b0110_arc15_strict_mem_open_port h0 h1

theorem iterated_D1_D4_open_cut_isPathConnected (j : ℕ) :
    IsPathConnected (((g^[j]) '' (D1 ∩ D4)) ∩ PortG) := by
  rw [← a0_arc21_range]
  apply iterated_cut_arc_pathConnected
  · rw [a0_arc21_range]
    exact Set.inter_subset_left.trans D1_subset_F
  · intro t h0 h1
    exact a0_arc21_strict_mem_open_port h0 h1

theorem iterated_D2_D3_open_cut_isPathConnected (j : ℕ) :
    IsPathConnected (((g^[j]) '' (D2 ∩ D3)) ∩ PortG) := by
  rw [← b0110_arc23_range]
  apply iterated_cut_arc_pathConnected
  · rw [b0110_arc23_range]
    exact Set.inter_subset_left.trans D2_subset_F
  · intro t h0 h1
    exact b0110_arc23_strict_mem_open_port h0 h1

private theorem components_of_pathConnected {S : Set stablePlane}
    (hS : IsPathConnected S) : Subsingleton (ConnectedComponents ↥S) := by
  letI : PathConnectedSpace ↥S := isPathConnected_iff_pathConnectedSpace.mp hS
  infer_instance

theorem iterated_D1_D2_open_cut_components_subsingleton (j : ℕ) :
    Subsingleton (ConnectedComponents ↥(((g^[j]) '' (D1 ∩ D2)) ∩ PortG)) :=
  components_of_pathConnected (iterated_D1_D2_open_cut_isPathConnected j)

theorem iterated_D1_D4_open_cut_components_subsingleton (j : ℕ) :
    Subsingleton (ConnectedComponents ↥(((g^[j]) '' (D1 ∩ D4)) ∩ PortG)) :=
  components_of_pathConnected (iterated_D1_D4_open_cut_isPathConnected j)

theorem iterated_D2_D3_open_cut_components_subsingleton (j : ℕ) :
    Subsingleton (ConnectedComponents ↥(((g^[j]) '' (D2 ∩ D3)) ∩ PortG)) :=
  components_of_pathConnected (iterated_D2_D3_open_cut_isPathConnected j)

private theorem components_of_subsingleton_set {S : Set stablePlane}
    (hS : S.Subsingleton) : Subsingleton (ConnectedComponents ↥S) := by
  constructor
  intro a b
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe b
  exact congrArg ConnectedComponents.mk (Subtype.ext (hS x.property y.property))

/-- All SIX literal pair cuts have at most one connected component at
EVERY level.  The empty pairs and singleton pair use their full identities;
the three arcs use strict-interval retention proved above. -/
theorem iterated_six_pair_open_cuts_components_subsingleton (j : ℕ) :
    Subsingleton (ConnectedComponents ↥(((g^[j]) '' (D1 ∩ D2)) ∩ PortG)) ∧
    Subsingleton (ConnectedComponents ↥(((g^[j]) '' (D1 ∩ D3)) ∩ PortG)) ∧
    Subsingleton (ConnectedComponents ↥(((g^[j]) '' (D1 ∩ D4)) ∩ PortG)) ∧
    Subsingleton (ConnectedComponents ↥(((g^[j]) '' (D2 ∩ D3)) ∩ PortG)) ∧
    Subsingleton (ConnectedComponents ↥(((g^[j]) '' (D2 ∩ D4)) ∩ PortG)) ∧
    Subsingleton (ConnectedComponents ↥(((g^[j]) '' (D3 ∩ D4)) ∩ PortG)) := by
  refine ⟨iterated_D1_D2_open_cut_components_subsingleton j,?_,
    iterated_D1_D4_open_cut_components_subsingleton j,
    iterated_D2_D3_open_cut_components_subsingleton j,?_,?_⟩
  · apply components_of_subsingleton_set
    rw [D1_inter_D3_whole_empty,Set.image_empty,Set.empty_inter]
    exact Set.subsingleton_empty
  · apply components_of_subsingleton_set
    rw [D2_inter_D4_whole_singleton,Set.image_singleton]
    exact Set.subsingleton_singleton.anti Set.inter_subset_left
  · apply components_of_subsingleton_set
    rw [D3_inter_D4_whole_empty,Set.image_empty,Set.empty_inter]
    exact Set.subsingleton_empty

/-- Genuine finiteness, on the actual subtype component spaces. -/
theorem iterated_six_pair_open_cuts_components_finite (j : ℕ) :
    Finite (ConnectedComponents ↥(((g^[j]) '' (D1 ∩ D2)) ∩ PortG)) ∧
    Finite (ConnectedComponents ↥(((g^[j]) '' (D1 ∩ D3)) ∩ PortG)) ∧
    Finite (ConnectedComponents ↥(((g^[j]) '' (D1 ∩ D4)) ∩ PortG)) ∧
    Finite (ConnectedComponents ↥(((g^[j]) '' (D2 ∩ D3)) ∩ PortG)) ∧
    Finite (ConnectedComponents ↥(((g^[j]) '' (D2 ∩ D4)) ∩ PortG)) ∧
    Finite (ConnectedComponents ↥(((g^[j]) '' (D3 ∩ D4)) ∩ PortG)) := by
  obtain ⟨h12,h13,h14,h23,h24,h34⟩ :=
    iterated_six_pair_open_cuts_components_subsingleton j
  letI := h12
  letI := h13
  letI := h14
  letI := h23
  letI := h24
  letI := h34
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

end RauzyN4.R148ActualRecursivePortArcRetentions

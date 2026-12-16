import RauzyN4.R148ActualRecursivePortRootIdentifications
import RauzyN4.R148ActualRecursiveOpenPortGeometry
import RauzyN4.R148RootBoundaryPunctureHomology
import RauzyN4.OriginalRootIntrinsicPointTypes
import RauzyN4.OriginalRootInteriorWitnesses
import RauzyN4.ColouredRootCharts
import RauzyN4.RootComplementTopology
import Mathlib.Tactic

/-!
UNVERIFIED_BY_NATIVE_WORKER

The complete intrinsic open disk of each actual recursive piece lies in the
literal open port.  A closed excluded lattice cover gives an actual open
two-tile neighbourhood at every original root-interior point.  Complete
colour-kernel exclusions localize the unequal-depth sides for D2 and D3.
All remaining rim points in the relative-open cut are joined through the
complete intrinsic interior, and the same proof holds for every g iterate.
No collar, side 1LC, alias certificate, or full-G fundamental-group result
is assumed or asserted.
-/

noncomputable section
open Set Pointwise Filter Topology
namespace RauzyN4.R148ActualRecursiveOpenDiskPorts
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine
open R148ActualRecursivePortInvariance
open R148ActualRecursiveOpenPortGeometry
open R148ActualRecursivePortRootIdentifications

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

local notation "PortG" => RauzyN4.R148ActualRecursivePortAffine.G

def rootPointPlane (r : Fin 12) (x : rootContact r) : stablePlane :=
  (rootPlaneHomeomorph r x : stablePlane)

@[simp] theorem rootPointPlane_val (r : Fin 12) (x : rootContact r) :
    (rootPointPlane r x : R4) = (x : R4) := rfl

/- The entire lattice, with precisely 0 and the specified neighbouring
   root vector excluded.  Deleting a point from an arbitrary closed set
   is not used to prove closedness. -/
def pairOtherLattice (r : Fin 12) : Set R4 :=
  nonzeroLattice ∩
    vectorTranslate (latticeVec (rootAt r)) '' nonzeroLattice

theorem pairOtherLattice_isClosed (r : Fin 12) : IsClosed (pairOtherLattice r) :=
  nonzeroLattice_isClosed.inter
    ((vectorTranslate (latticeVec (rootAt r))).isClosedMap _ nonzeroLattice_isClosed)

private theorem zero_not_mem_nonzeroLattice : (0 : R4) ∉ nonzeroLattice := by
  rintro ⟨q,⟨_,hq0⟩,he⟩
  apply hq0
  funext i
  have hi : (q i : ℝ) = 0 := congrFun he i
  exact_mod_cast hi

theorem mem_pairOtherLattice_iff (r : Fin 12) (x : R4) :
    x ∈ pairOtherLattice r ↔
      ∃ q : Z4, IsA3 q ∧ q ≠ 0 ∧ q ≠ rootAt r ∧ latticeVec q = x := by
  constructor
  · rintro ⟨⟨q,⟨hq,hq0⟩,rfl⟩,hshift⟩
    refine ⟨q,hq,hq0,?_,rfl⟩
    intro hqr
    obtain ⟨z,hz,he⟩ := hshift
    have he' : latticeVec (rootAt r) + z = latticeVec (rootAt r) := by
      change latticeVec (rootAt r) + z = latticeVec q at he
      simpa only [hqr] using he
    have hz0 : z = 0 := add_left_cancel (by simpa only [add_zero] using he')
    exact zero_not_mem_nonzeroLattice (hz0 ▸ hz)
  · rintro ⟨q,hq,hq0,hqr,rfl⟩
    refine ⟨⟨q,⟨hq,hq0⟩,rfl⟩,?_⟩
    refine ⟨latticeVec (q-rootAt r),
      ⟨q-rootAt r,⟨IsA3_sub hq (rootAt_a3 r),sub_ne_zero.mpr hqr⟩,rfl⟩,?_⟩
    change latticeVec (rootAt r) + latticeVec (q-rootAt r) = latticeVec q
    rw [latticeVec_sub]
    abel

def pairOtherCover (r : Fin 12) : Set R4 := originalTile + pairOtherLattice r

theorem pairOtherCover_isClosed (r : Fin 12) : IsClosed (pairOtherCover r) :=
  (pairOtherLattice_isClosed r).add_left_of_isCompact originalTile_isCompact

theorem mem_pairOtherCover_iff (r : Fin 12) (x : R4) :
    x ∈ pairOtherCover r ↔
      ∃ q : Z4, IsA3 q ∧ q ≠ 0 ∧ q ≠ rootAt r ∧ x ∈ translatedTile q := by
  constructor
  · rintro ⟨z,hz,l,hl,rfl⟩
    obtain ⟨q,hq,hq0,hqr,rfl⟩ := (mem_pairOtherLattice_iff r l).mp hl
    refine ⟨q,hq,hq0,hqr,?_⟩
    change z + latticeVec q - latticeVec q ∈ originalTile
    rwa [add_sub_cancel_right]
  · rintro ⟨q,hq,hq0,hqr,hx⟩
    exact ⟨x-latticeVec q,hx,latticeVec q,
      (mem_pairOtherLattice_iff r _).mpr ⟨q,hq,hq0,hqr,rfl⟩,
      sub_add_cancel x _⟩

def pairExclusiveRegion (r : Fin 12) : Set stablePlane :=
  (Subtype.val ⁻¹' pairOtherCover r)ᶜ

theorem pairExclusiveRegion_isOpen (r : Fin 12) : IsOpen (pairExclusiveRegion r) :=
  ((pairOtherCover_isClosed r).preimage continuous_subtype_val).isOpen_compl

theorem pairExclusiveRegion_subset_pair (r : Fin 12) :
    pairExclusiveRegion r ⊆ planeTranslate 0 ∪ planeTranslate (rootAt r) := by
  intro x hx
  obtain ⟨q,hq,ht⟩ := original_lattice_cover (x : R4) x.property
  by_cases hq0 : q = 0
  · subst q
    exact Or.inl ht
  by_cases hqr : q = rootAt r
  · subst q
    exact Or.inr ht
  exact (hx ((mem_pairOtherCover_iff r (x : R4)).mpr
    ⟨q,hq,hq0,hqr,ht⟩)).elim

theorem intrinsic_root_mem_pairExclusiveRegion (r : Fin 12)
    (x : rootContact r) (hx : x ∈ rootIntrinsicInterior r) :
    rootPointPlane r x ∈ pairExclusiveRegion r := by
  intro hh
  obtain ⟨q,hq,hq0,hqr,hxq⟩ := (mem_pairOtherCover_iff r (x : R4)).mp hh
  exact (root_intrinsic_interior_iff_no_third_tile r x).mp hx q hq hq0 hqr hxq

/-- A true neighbourhood of every root-interior point in the ambient stable
plane; its whole carrier consists only of the two complete original tiles. -/
theorem intrinsic_root_pair_neighborhood (r : Fin 12)
    (x : rootContact r) (hx : x ∈ rootIntrinsicInterior r) :
    ∃ N : Set stablePlane, IsOpen N ∧ rootPointPlane r x ∈ N ∧
      N ⊆ planeTranslate 0 ∪ planeTranslate (rootAt r) :=
  ⟨pairExclusiveRegion r,pairExclusiveRegion_isOpen r,
    intrinsic_root_mem_pairExclusiveRegion r x hx,pairExclusiveRegion_subset_pair r⟩

theorem intrinsic_root_mem_pair_interior (r : Fin 12)
    (x : rootContact r) (hx : x ∈ rootIntrinsicInterior r) :
    rootPointPlane r x ∈ interior (planeTranslate 0 ∪ planeTranslate (rootAt r)) := by
  obtain ⟨N,hN,hxN,hsub⟩ := intrinsic_root_pair_neighborhood r x hx
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hN.mem_nhds hxN) hsub)

/- Every nonzero colour is retained in this closed obstruction. -/
def nonzeroColours : Set R4 := ⋃ j : Fin 3, Coloured.tile j.succ

theorem nonzeroColours_isClosed : IsClosed nonzeroColours :=
  isClosed_iUnion_of_finite fun j => (Coloured.tile_compact j.succ).isClosed

private theorem tile_zero_of_not_nonzeroColours {x : R4}
    (hx : x ∈ originalTile) (hnot : x ∉ nonzeroColours) : x ∈ Coloured.tile 0 := by
  rw [← Coloured.tiles_cover] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  fin_cases i
  · exact hi
  · exact (hnot (mem_iUnion.mpr ⟨(0 : Fin 3),hi⟩)).elim
  · exact (hnot (mem_iUnion.mpr ⟨(1 : Fin 3),hi⟩)).elim
  · exact (hnot (mem_iUnion.mpr ⟨(2 : Fin 3),hi⟩)).elim

/-- These are actual all-tail rank certificates, with every first colour
and every excluded second colour quantified. -/
theorem shifted_colour_rank_certificates :
    (∀ i : Coloured.Colour, ∀ j : Fin 3,
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId 10 i j.succ)) ∧
    (∀ i : Coloured.Colour, ∀ j : Fin 3,
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId 11 i j.succ)) := by decide

private theorem root_shift_avoids_nonzeroColours (r : Fin 12)
    (hr : ∀ i : Coloured.Colour, ∀ j : Fin 3,
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId r i j.succ))
    (x : rootContact r) : (x : R4) - latticeVec (rootAt r) ∉ nonzeroColours := by
  intro hh
  obtain ⟨j,hj⟩ := mem_iUnion.mp hh
  have hx : (x : R4) ∈ ⋃ i : Coloured.Colour,Coloured.tile i := by
    rw [Coloured.tiles_cover]
    exact x.property.1
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hchart : (x : R4) ∈ Coloured.Kernel.rootChart r i j.succ := by
    refine ⟨hi,?_⟩
    rwa [proj_on_a3 (rootAt_a3 r)]
  rw [(Coloured.Kernel.rootChart_empty_iff r i j.succ).mpr (hr i j)] at hchart
  exact hchart.elim

theorem root10_shift_avoids_nonzeroColours (x : rootContact 10) :
    (x : R4) - latticeVec (rootAt 10) ∉ nonzeroColours :=
  root_shift_avoids_nonzeroColours 10 shifted_colour_rank_certificates.1 x

theorem root11_shift_avoids_nonzeroColours (x : rootContact 11) :
    (x : R4) - latticeVec (rootAt 11) ∉ nonzeroColours :=
  root_shift_avoids_nonzeroColours 11 shifted_colour_rank_certificates.2 x

def rootZeroNeighbour (r : Fin 12) : Set stablePlane :=
  planeTranslate 0 ∪ {x | (x : R4)-latticeVec (rootAt r) ∈ Coloured.tile 0}

def rootZeroRegion (r : Fin 12) : Set stablePlane :=
  pairExclusiveRegion r ∩
    {x | (x : R4)-latticeVec (rootAt r) ∉ nonzeroColours}

theorem rootZeroRegion_isOpen (r : Fin 12) : IsOpen (rootZeroRegion r) :=
  (pairExclusiveRegion_isOpen r).inter
    (nonzeroColours_isClosed.isOpen_compl.preimage
      (continuous_subtype_val.sub continuous_const))

theorem rootZeroRegion_subset_zeroNeighbour (r : Fin 12) :
    rootZeroRegion r ⊆ rootZeroNeighbour r := by
  intro x hx
  rcases pairExclusiveRegion_subset_pair r hx.1 with hx0 | hxr
  · exact Or.inl hx0
  · exact Or.inr (tile_zero_of_not_nonzeroColours hxr hx.2)

private theorem root_mem_zeroNeighbour_interior (r : Fin 12)
    (x : rootContact r) (hx : x ∈ rootIntrinsicInterior r)
    (hc : (x : R4)-latticeVec (rootAt r) ∉ nonzeroColours) :
    rootPointPlane r x ∈ interior (rootZeroNeighbour r) := by
  have hp : rootPointPlane r x ∈ rootZeroRegion r :=
    ⟨intrinsic_root_mem_pairExclusiveRegion r x hx,hc⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((rootZeroRegion_isOpen r).mem_nhds hp) (rootZeroRegion_subset_zeroNeighbour r))

/- The integer certificates below compare whole ambient maps.  In
   particular, no endpoint, finite suffix, or sampled root point is used. -/
theorem wordHomeomorph_comp_planeLatticeShift (short long : PairWord) (q : Z4)
    (hlen : long.length = short.length)
    (hshift : wordShift long = wordShift short + (integerM^[short.length]) q)
    (x : stablePlane) :
    wordHomeomorph long x = wordHomeomorph short (planeLatticeShift q x) := by
  apply Subtype.ext
  rw [wordHomeomorph_formula,wordHomeomorph_formula]
  change proj (wordShift long) + (H^[long.length]) (x : R4) =
    proj (wordShift short) + (H^[short.length]) (proj q + (x : R4))
  rw [hlen,hshift,proj_add,iterate_add,iterate_proj]
  abel

theorem a0_frame_root9 (x : stablePlane) :
    wordHomeomorph (word b010Blocks) x =
      wordHomeomorph (word a0Blocks) (planeLatticeShift (rootAt 9) x) :=
  wordHomeomorph_comp_planeLatticeShift _ _ _ (by decide) (by decide) x

theorem a0_frame_root10 (x : stablePlane) :
    wordHomeomorph (word b110Blocks) x =
      wordHomeomorph (word a0Blocks) (planeLatticeShift (rootAt 10) x) :=
  wordHomeomorph_comp_planeLatticeShift _ _ _ (by decide) (by decide) x

private theorem a0_cell_subset_A : planeCell a0Blocks ⊆ A :=
  R148ActualCofinalStoppingCores.planeCell_append_subset aBlocks [0]

private theorem b010_cell_subset_B : planeCell b010Blocks ⊆ B :=
  R148ActualCofinalStoppingCores.planeCell_append_subset bBlocks [0,1]

private theorem b0110_cell_subset_B : planeCell b0110Blocks ⊆ B :=
  R148ActualCofinalStoppingCores.planeCell_append_subset bBlocks [0,2]

private theorem b110_cell_subset_B : planeCell b110Blocks ⊆ B :=
  R148ActualCofinalStoppingCores.planeCell_append_subset bBlocks [2]

private theorem a110_cell_subset_A : planeCell a110Blocks ⊆ A :=
  R148ActualCofinalStoppingCores.planeCell_append_subset aBlocks [2]

private theorem a0_pair9_image_subset :
    wordHomeomorph (word a0Blocks) ''
      (planeTranslate 0 ∪ planeTranslate (rootAt 9)) ⊆ A ∪ B := by
  rintro y ⟨x,hx,rfl⟩
  rcases hx with hx | hx
  · exact Or.inl (a0_cell_subset_A
      ((planeCell_eq_homeomorph_image a0Blocks).symm ▸ ⟨x,hx,rfl⟩))
  · rw [← planeLatticeShift_tile (rootAt_a3 9)] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    rw [← a0_frame_root9]
    exact Or.inr (b010_cell_subset_B
      ((planeCell_eq_homeomorph_image b010Blocks).symm ▸ ⟨z,hz,rfl⟩))

private theorem a0_pair10_image_subset :
    wordHomeomorph (word a0Blocks) ''
      (planeTranslate 0 ∪ planeTranslate (rootAt 10)) ⊆ A ∪ B := by
  rintro y ⟨x,hx,rfl⟩
  rcases hx with hx | hx
  · exact Or.inl (a0_cell_subset_A
      ((planeCell_eq_homeomorph_image a0Blocks).symm ▸ ⟨x,hx,rfl⟩))
  · rw [← planeLatticeShift_tile (rootAt_a3 10)] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    rw [← a0_frame_root10]
    exact Or.inr (b110_cell_subset_B
      ((planeCell_eq_homeomorph_image b110Blocks).symm ▸ ⟨z,hz,rfl⟩))

private theorem image_interior_mem {E S : Set stablePlane}
    (e : stablePlane ≃ₜ stablePlane) {x : stablePlane}
    (hx : x ∈ interior E) (himage : e '' E ⊆ S) : e x ∈ interior S := by
  have hp : e x ∈ e '' interior E := ⟨x,hx,rfl⟩
  rw [e.image_interior] at hp
  exact interior_mono himage hp

theorem D1_intrinsic_interior_mem_open_union (x : rootContact 9)
    (hx : x ∈ rootIntrinsicInterior 9) :
    wordHomeomorph (word a0Blocks) (rootPointPlane 9 x) ∈ interior (A ∪ B) :=
  image_interior_mem _ (intrinsic_root_mem_pair_interior 9 x hx)
    a0_pair9_image_subset

theorem D4_intrinsic_interior_mem_open_union (x : rootContact 10)
    (hx : x ∈ rootIntrinsicInterior 10) :
    wordHomeomorph (word a0Blocks) (rootPointPlane 10 x) ∈ interior (A ∪ B) :=
  image_interior_mem _ (intrinsic_root_mem_pair_interior 10 x hx)
    a0_pair10_image_subset

@[simp] theorem planeLatticeShift_branch_zero (q : Z4) (x : stablePlane) :
    planeLatticeShift q (planeBranch 0 x) = planeBranch q x := by
  apply Subtype.ext
  change proj q + (proj 0 + H (x : R4)) = proj q + H (x : R4)
  rw [proj_zero,zero_add]

private theorem shifted_zero_point_representation (r : Fin 12) (y : stablePlane)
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

theorem b0110_shifted_root10_zero_frame (z : stablePlane) :
    wordHomeomorph (word b0110Blocks)
        (planeLatticeShift (rootAt 10) (planeBranch 0 z)) =
      wordHomeomorph (word a0Blocks) (wordHomeomorph (word [1]) z) := by
  rw [planeLatticeShift_branch_zero,
    wordHomeomorph_comp_planeBranch (word a0Blocks) (word b0110Blocks)
      (Coloured.Kernel.carryVector 29) (by decide) (by decide)]
  apply congrArg (wordHomeomorph (word a0Blocks))
  apply Subtype.ext
  rw [wordHomeomorph_formula]
  change branchAffine (Coloured.Kernel.carryVector 29)
      (branchAffine (rootAt 10) (z : R4)) =
    proj (wordShift (word [1])) + (H^[(word [1]).length]) (z : R4)
  have hs : Coloured.Kernel.carryVector 29 + (integerM^[1]) (rootAt 10) =
      wordShift (word [1]) := by decide
  have hl : (word [1]).length = 2 := by decide
  rw [branch_eq_macro,branch_eq_macro,macroAffine_comp,hs,hl]
  rfl

theorem b0110_shifted_root11_zero_frame (z : stablePlane) :
    wordHomeomorph (word b0110Blocks)
        (planeLatticeShift (rootAt 11) (planeBranch 0 z)) =
      wordHomeomorph (word a110Blocks) z := by
  rw [planeLatticeShift_branch_zero]
  exact (wordHomeomorph_comp_planeBranch (word b0110Blocks) (word a110Blocks)
    (rootAt 11) (by decide) (by decide) z).symm

private theorem b0110_zeroNeighbour10_image_subset :
    wordHomeomorph (word b0110Blocks) '' rootZeroNeighbour 10 ⊆ A ∪ B := by
  rintro y ⟨x,hx,rfl⟩
  rcases hx with hx | hx
  · exact Or.inr (b0110_cell_subset_B
      ((planeCell_eq_homeomorph_image b0110Blocks).symm ▸ ⟨x,hx,rfl⟩))
  · obtain ⟨z,hz,rfl⟩ := shifted_zero_point_representation 10 x hx
    rw [b0110_shifted_root10_zero_frame]
    have hz1 : wordHomeomorph (word [1]) z ∈ planeTranslate 0 :=
      planeCylinder_subset_tile _ ((wordHomeomorph_image_tile _).subset ⟨z,hz,rfl⟩)
    exact Or.inl (a0_cell_subset_A
      ((planeCell_eq_homeomorph_image a0Blocks).symm ▸
        ⟨wordHomeomorph (word [1]) z,hz1,rfl⟩))

private theorem b0110_zeroNeighbour11_image_subset :
    wordHomeomorph (word b0110Blocks) '' rootZeroNeighbour 11 ⊆ A ∪ B := by
  rintro y ⟨x,hx,rfl⟩
  rcases hx with hx | hx
  · exact Or.inr (b0110_cell_subset_B
      ((planeCell_eq_homeomorph_image b0110Blocks).symm ▸ ⟨x,hx,rfl⟩))
  · obtain ⟨z,hz,rfl⟩ := shifted_zero_point_representation 11 x hx
    rw [b0110_shifted_root11_zero_frame]
    exact Or.inl (a110_cell_subset_A
      ((planeCell_eq_homeomorph_image a110Blocks).symm ▸ ⟨z,hz,rfl⟩))

theorem D2_intrinsic_interior_mem_open_union (x : rootContact 10)
    (hx : x ∈ rootIntrinsicInterior 10) :
    wordHomeomorph (word b0110Blocks) (rootPointPlane 10 x) ∈ interior (A ∪ B) :=
  image_interior_mem _
    (root_mem_zeroNeighbour_interior 10 x hx (root10_shift_avoids_nonzeroColours x))
    b0110_zeroNeighbour10_image_subset

theorem D3_intrinsic_interior_mem_open_union (x : rootContact 11)
    (hx : x ∈ rootIntrinsicInterior 11) :
    wordHomeomorph (word b0110Blocks) (rootPointPlane 11 x) ∈ interior (A ∪ B) :=
  image_interior_mem _
    (root_mem_zeroNeighbour_interior 11 x hx (root11_shift_avoids_nonzeroColours x))
    b0110_zeroNeighbour11_image_subset

/-- Every point of each COMPLETE intrinsic open disk is in the literal
   relative-open port.  This covers all root points and all their addresses. -/
theorem whole_piece_intrinsic_interior_mem_open_port (i : Fin 4)
    (x : rootContact (pieceRoot i)) (hx : x ∈ rootIntrinsicInterior (pieceRoot i)) :
    (wholeRootPieceHomeomorph i x : stablePlane) ∈ PortG := by
  constructor
  · have hp : (wholeRootPieceHomeomorph i x : stablePlane) ∈ portPiece i :=
      (wholeRootPieceHomeomorph i x).property
    exact portPiece_subset_F i hp
  · rw [wholeRootPieceHomeomorph_plane_value]
    fin_cases i
    · exact D1_intrinsic_interior_mem_open_union x hx
    · exact D2_intrinsic_interior_mem_open_union x hx
    · exact D3_intrinsic_interior_mem_open_union x hx
    · exact D4_intrinsic_interior_mem_open_union x hx

theorem iterate_whole_piece_intrinsic_interior_mem_open_port (j : ℕ) (i : Fin 4)
    (x : rootContact (pieceRoot i)) (hx : x ∈ rootIntrinsicInterior (pieceRoot i)) :
    (g^[j]) (wholeRootPieceHomeomorph i x : stablePlane) ∈ PortG :=
  iterate_image_open_port_subset j
    ⟨(wholeRootPieceHomeomorph i x : stablePlane),
      whole_piece_intrinsic_interior_mem_open_port i x hx,rfl⟩

/- The intrinsic interior is path connected in the ROOT subtype, and
   dense in that same whole root.  These are the actual Cell interior and
   the existing full exclusive-point density theorem, respectively. -/
theorem rootIntrinsicInterior_isPathConnected (r : Fin 12) :
    IsPathConnected (rootIntrinsicInterior r) := by
  obtain ⟨D,hI,_,_,_⟩ := R148OriginalRootCellDisks.actual_root_cell_exists r
  have hp : IsPathConnected (interior (boundaryFace r)) :=
    hI ▸ D.inside_pathConnected
  have hs : IsPathConnected
      (Subtype.val ⁻¹' interior (boundaryFace r) : Set (boundaryFace r)) :=
    hp.preimage_coe interior_subset
  change IsPathConnected ((rootBoundaryFaceHomeomorph r) ⁻¹'
    (Subtype.val ⁻¹' interior (boundaryFace r)))
  exact (rootBoundaryFaceHomeomorph r).isPathConnected_preimage.mpr hs

theorem rootIntrinsicInterior_closure (r : Fin 12) :
    closure (rootIntrinsicInterior r) = univ := by
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    intrinsicInterior_ambient_dense]
  ext x
  simp only [mem_preimage,mem_univ,iff_true]
  exact x.property

/- This helper uses whole-root local path connectivity and density only
   after the complete interior inclusion has been proved geometrically.
   It joins EVERY retained perimeter point; it does not delete aliases. -/
private theorem root_open_superset_intrinsic_isPathConnected (r : Fin 12)
    (U : Set (rootContact r)) (hU : IsOpen U)
    (hIU : rootIntrinsicInterior r ⊆ U) : IsPathConnected U := by
  letI : LocallyPathConnectedSpace (rootContact r) :=
    rootContact_locallyPathConnectedSpace r
  let a := rootExclusiveInteriorPoint r
  have ha : a ∈ rootIntrinsicInterior r := rootExclusiveInteriorPoint_mem r
  refine ⟨a,hIU ha,?_⟩
  intro x hx
  have hcl : x ∈ closure (rootIntrinsicInterior r) := by
    rw [rootIntrinsicInterior_closure]
    exact mem_univ _
  exact (join_from_closure_in_open hU (rootIntrinsicInterior_isPathConnected r)
    hIU hcl hx ha).symm

@[simp] theorem pieceSet_eq_portPiece (i : Fin 4) : pieceSet i = portPiece i := rfl

def iteratedPieceMap (j : ℕ) (i : Fin 4)
    (x : rootContact (pieceRoot i)) : stablePlane :=
  (g^[j]) (wholeRootPieceHomeomorph i x : stablePlane)

theorem iteratedPieceMap_continuous (j : ℕ) (i : Fin 4) :
    Continuous (iteratedPieceMap j i) :=
  (g.continuous.iterate j).comp
    (continuous_subtype_val.comp (wholeRootPieceHomeomorph i).continuous)

/-- The standard closed-disk coordinates are the already proved actual
   boundary-fixed root model, followed by the literal entire piece map. -/
def iteratedDiskPieceMap (j : ℕ) (i : Fin 4)
    (u : R148RootBoundaryPunctureHomology.unitDisk) : stablePlane :=
  iteratedPieceMap j i
    ((R148RootBoundaryPunctureHomology.boundaryFixedModel (pieceRoot i)).homeomorph.symm u)

/-- A literal whole OPEN Euclidean disk image, for every actual piece and
   every iterate, lies in G.  The point and the piece are universally quantified. -/
theorem mapped_whole_openDisk_subset_open_port (j : ℕ) (i : Fin 4) :
    iteratedDiskPieceMap j i ''
      {u : R148RootBoundaryPunctureHomology.unitDisk |
        (u : R148RootBoundaryPunctureHomology.Plane2) ∈
          Metric.ball (0 : R148RootBoundaryPunctureHomology.Plane2) 1} ⊆ PortG := by
  rintro y ⟨u,hu,rfl⟩
  apply iterate_whole_piece_intrinsic_interior_mem_open_port
  change (rootBoundaryFaceHomeomorph (pieceRoot i)
    ((R148RootBoundaryPunctureHomology.boundaryFixedModel (pieceRoot i)).homeomorph.symm u)
      : BoundarySpace) ∈ interior (boundaryFace (pieceRoot i))
  apply (R148RootBoundaryPunctureHomology.boundaryFixedModel_mem_ball_iff _ _).mp
  have hu' : (u : R148RootBoundaryPunctureHomology.Plane2) ∈ Metric.ball 0 1 := hu
  simpa only [Homeomorph.apply_symm_apply] using hu'

/-- The actual relative-open cut, pulled back along the WHOLE root map. -/
def iteratedPieceOpenDomain (j : ℕ) (i : Fin 4) : Set (rootContact (pieceRoot i)) :=
  iteratedPieceMap j i ⁻¹' interior (A ∪ B)

theorem iteratedPieceOpenDomain_isOpen (j : ℕ) (i : Fin 4) :
    IsOpen (iteratedPieceOpenDomain j i) :=
  isOpen_interior.preimage (iteratedPieceMap_continuous j i)

theorem intrinsic_interior_subset_iteratedPieceOpenDomain (j : ℕ) (i : Fin 4) :
    rootIntrinsicInterior (pieceRoot i) ⊆ iteratedPieceOpenDomain j i := by
  intro x hx
  exact (iterate_whole_piece_intrinsic_interior_mem_open_port j i x hx).2

theorem iteratedPieceOpenDomain_isPathConnected (j : ℕ) (i : Fin 4) :
    IsPathConnected (iteratedPieceOpenDomain j i) :=
  root_open_superset_intrinsic_isPathConnected (pieceRoot i) _
    (iteratedPieceOpenDomain_isOpen j i)
    (intrinsic_interior_subset_iteratedPieceOpenDomain j i)

/-- Both sides of this equality are complete sets.  No boundary point of
   a retained relative-open cut is discarded when moving to root coordinates. -/
theorem iteratedPieceOpenDomain_image (j : ℕ) (i : Fin 4) :
    iteratedPieceMap j i '' iteratedPieceOpenDomain j i =
      ((g^[j]) '' portPiece i) ∩ PortG := by
  apply Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    have hp : (wholeRootPieceHomeomorph i x : stablePlane) ∈ portPiece i := by
      rw [← pieceSet_eq_portPiece]
      exact (wholeRootPieceHomeomorph i x).property
    have hc : iteratedPieceMap j i x ∈ (g^[j]) '' portPiece i :=
      ⟨(wholeRootPieceHomeomorph i x : stablePlane),hp,rfl⟩
    exact ⟨hc,iterate_image_subset_F_of_subset (portPiece_subset_F i) j hc,hx⟩
  · rintro y ⟨⟨z,hz,hzy⟩,hy⟩
    have hz' : z ∈ pieceSet i := by
      rwa [pieceSet_eq_portPiece]
    obtain ⟨x,hxe⟩ := (wholeRootPieceHomeomorph i).surjective ⟨z,hz'⟩
    have hev : (wholeRootPieceHomeomorph i x : stablePlane) = z :=
      congrArg Subtype.val hxe
    refine ⟨x,?_,?_⟩
    · change (g^[j]) (wholeRootPieceHomeomorph i x : stablePlane) ∈ interior (A ∪ B)
      rw [hev,hzy]
      exact hy.2
    · change (g^[j]) (wholeRootPieceHomeomorph i x : stablePlane) = y
      exact (congrArg (g^[j]) hev).trans hzy

/-- Every iterated COMPLETE disk piece, cut by the literal open port,
   is nonempty and path connected, including all its retained rim points. -/
theorem iterated_open_piece_isPathConnected (j : ℕ) (i : Fin 4) :
    IsPathConnected (((g^[j]) '' portPiece i) ∩ PortG) := by
  rw [← iteratedPieceOpenDomain_image]
  exact (iteratedPieceOpenDomain_isPathConnected j i).image
    (iteratedPieceMap_continuous j i)

theorem open_piece_isPathConnected (i : Fin 4) :
    IsPathConnected (portPiece i ∩ PortG) := by
  simpa only [Function.iterate_zero,id_eq,image_id] using
    iterated_open_piece_isPathConnected 0 i

theorem iterated_open_piece_joined (j : ℕ) (i : Fin 4) (x y : stablePlane)
    (hx : x ∈ ((g^[j]) '' portPiece i) ∩ PortG)
    (hy : y ∈ ((g^[j]) '' portPiece i) ∩ PortG) :
    JoinedIn (((g^[j]) '' portPiece i) ∩ PortG) x y :=
  (iterated_open_piece_isPathConnected j i).joinedIn x hx y hy

end RauzyN4.R148ActualRecursiveOpenDiskPorts

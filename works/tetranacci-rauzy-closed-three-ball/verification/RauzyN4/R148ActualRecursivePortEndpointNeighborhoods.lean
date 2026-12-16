import RauzyN4.R148ActualRecursivePortArcRetentions
import RauzyN4.CommonPointSemantics
import RauzyN4.ArcEndpoints
import Mathlib.Tactic

/-!
UNVERIFIED_BY_NATIVE_WORKER

Actual selected OPEN neighbourhoods of the two recursive-port endpoints.
The complete periodic-star theorem handles every original lattice tile,
including the balanced sixth tile at X.  Whole allowed return-colour pieces
are identified with complete selected A/B stopping cells by ambient affine
identities.  The two excluded colours at X are rejected by a genuine
positive-rank original pair contact; Y uses the complete root10/root11
colour exclusions.  No RetainedAnchors/DP theorem, sampled star, selected
address, intrinsic-interior assertion, collar, or pi1 certificate is used.
-/

noncomputable section
open Set Pointwise Filter Topology
open scoped Classical

namespace RauzyN4.R148ActualRecursivePortEndpointNeighborhoods
open ReversingZipper OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortInvariance
open R148ActualRecursivePortDecomposition
open R148ActualRecursivePortRootIdentifications
open R148ActualRecursivePortIntersections
open R148ActualRecursiveOpenDiskPorts
open R148ActualRecursivePortArcRetentions
open R148ActualRootArcExclusiveNeighborhoods

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

local notation "PortG" => RauzyN4.R148ActualRecursivePortAffine.G

/- A closed excluded lattice carrier for a COMPLETE periodic star.
   The intersection of translated nonzero lattices keeps closedness genuine;
   no unjustified deletion of finitely many points from a closed set occurs. -/
def starOtherLattice (a : Mask) : Set R4 :=
  nonzeroLattice ∩
    ⋂ q ∈ periodicStar a, vectorTranslate (latticeVec q) '' nonzeroLattice

theorem starOtherLattice_isClosed (a : Mask) : IsClosed (starOtherLattice a) :=
  nonzeroLattice_isClosed.inter (isClosed_iInter fun q => isClosed_iInter fun _ =>
    (vectorTranslate (latticeVec q)).isClosedMap _ nonzeroLattice_isClosed)

private theorem zero_not_mem_nonzeroLattice : (0 : R4) ∉ nonzeroLattice := by
  rintro ⟨q,⟨_,hq0⟩,he⟩
  apply hq0
  funext i
  have hi : (q i : ℝ) = 0 := congrFun he i
  exact_mod_cast hi

theorem mem_starOtherLattice_iff (a : Mask) (x : R4) :
    x ∈ starOtherLattice a ↔
      ∃ q : Z4, IsA3 q ∧ q ∉ periodicStar a ∧ latticeVec q = x := by
  constructor
  · rintro ⟨⟨q,⟨hq,_⟩,rfl⟩,hrest⟩
    refine ⟨q,hq,?_,rfl⟩
    intro hqS
    obtain ⟨z,hz,he⟩ := mem_iInter₂.mp hrest q hqS
    have he' : latticeVec q + z = latticeVec q := by
      change latticeVec q + z = latticeVec q at he
      exact he
    have hz0 : z = 0 := add_left_cancel (by simpa only [add_zero] using he')
    exact zero_not_mem_nonzeroLattice (hz0 ▸ hz)
  · rintro ⟨q,hq,hqS,rfl⟩
    refine ⟨⟨q,⟨hq,?_⟩,rfl⟩,mem_iInter₂.mpr ?_⟩
    · intro hq0
      subst q
      exact hqS (periodicStar_zero a)
    · intro s hs
      have hqs : q ≠ s := by
        intro he
        exact hqS (he.symm ▸ hs)
      refine ⟨latticeVec (q-s),
        ⟨q-s,⟨IsA3_sub hq (periodicStar_a3 a s hs),sub_ne_zero.mpr hqs⟩,rfl⟩,?_⟩
      change latticeVec s + latticeVec (q-s) = latticeVec q
      rw [latticeVec_sub]
      abel

def starOtherCover (a : Mask) : Set R4 := originalTile + starOtherLattice a

theorem starOtherCover_isClosed (a : Mask) : IsClosed (starOtherCover a) :=
  (starOtherLattice_isClosed a).add_left_of_isCompact originalTile_isCompact

theorem mem_starOtherCover_iff (a : Mask) (x : R4) :
    x ∈ starOtherCover a ↔
      ∃ q : Z4, IsA3 q ∧ q ∉ periodicStar a ∧ x ∈ translatedTile q := by
  constructor
  · rintro ⟨z,hz,l,hl,rfl⟩
    obtain ⟨q,hq,hqS,rfl⟩ := (mem_starOtherLattice_iff a l).mp hl
    refine ⟨q,hq,hqS,?_⟩
    change z + latticeVec q - latticeVec q ∈ originalTile
    rwa [add_sub_cancel_right]
  · rintro ⟨q,hq,hqS,hx⟩
    exact ⟨x-latticeVec q,hx,latticeVec q,
      (mem_starOtherLattice_iff a _).mpr ⟨q,hq,hqS,rfl⟩,
      sub_add_cancel x _⟩

def starExclusiveRegion (a : Mask) : Set stablePlane :=
  (Subtype.val ⁻¹' starOtherCover a)ᶜ

theorem starExclusiveRegion_isOpen (a : Mask) : IsOpen (starExclusiveRegion a) :=
  ((starOtherCover_isClosed a).preimage continuous_subtype_val).isOpen_compl

theorem starExclusiveRegion_subset_star (a : Mask) :
    starExclusiveRegion a ⊆ ⋃ q ∈ periodicStar a, planeTranslate q := by
  intro x hx
  obtain ⟨q,hq,ht⟩ := original_lattice_cover (x : R4) x.property
  by_cases hqS : q ∈ periodicStar a
  · exact mem_iUnion₂.mpr ⟨q,hqS,ht⟩
  exact (hx ((mem_starOtherCover_iff a (x : R4)).mpr ⟨q,hq,hqS,ht⟩)).elim

def periodicPlanePoint (a : Mask) : stablePlane :=
  ⟨periodicPoint a,periodicPoint_mem_plane a⟩

theorem periodicPlanePoint_mem_exclusive (a : Mask) (ha : a ∈ nontrivialPeriods) :
    periodicPlanePoint a ∈ starExclusiveRegion a := by
  intro hh
  obtain ⟨q,hq,hqS,hxq⟩ := (mem_starOtherCover_iff a (periodicPoint a)).mp hh
  exact hqS ((periodicPoint_tile_iff ha hq).mp hxq)

/- Actual endpoint masks, their exact complete stars, and their original
   rational-point identities.  X has FIVE nonzero neighbours, SIX tiles. -/
def xMask : Mask := ![true,false,false,true]
def yMask : Mask := ![true,false,false,false]
def balancedX : Z4 := ![1,-1,-1,1]

theorem xMask_nontrivial : xMask ∈ nontrivialPeriods := by decide
theorem yMask_nontrivial : yMask ∈ nontrivialPeriods := by decide

theorem x_complete_star : periodicStar xMask =
    {0,rootAt 3,rootAt 5,balancedX,rootAt 9,rootAt 10} := by decide

theorem y_complete_star : periodicStar yMask =
    {0,rootAt 9,rootAt 10,rootAt 11} := by decide

theorem kernel91_eq_periodicPlanePoint : kernelPoint 91 = periodicPlanePoint xMask := by
  apply Subtype.ext
  change Coloured.Kernel.witnessPoint 91 = periodicPoint xMask
  have hn : periodNumerator xMask = Coloured.Kernel.witnessNum 91 := by decide
  rw [periodicPoint_as_thirdPoint,hn]
  simp only [Coloured.Kernel.witnessPoint,Coloured.Kernel.rationalPoint,
    Coloured.Kernel.witnessDenominator,thirdPoint,one_div]
  norm_num

theorem kernel92_eq_periodicPlanePoint : kernelPoint 92 = periodicPlanePoint yMask := by
  apply Subtype.ext
  change Coloured.Kernel.witnessPoint 92 = periodicPoint yMask
  have hn : periodNumerator yMask = Coloured.Kernel.witnessNum 92 := by decide
  rw [periodicPoint_as_thirdPoint,hn]
  simp only [Coloured.Kernel.witnessPoint,Coloured.Kernel.rationalPoint,
    Coloured.Kernel.witnessDenominator,thirdPoint,one_div]
  norm_num

/-- A literal actual Y, independent of the pending RetainedAnchors module. -/
def endpointY : stablePlane := b0110Map (kernelPoint 92)

theorem b00Point_eq_arc21_right :
    b00Point = mappedRootArc a0Map 21 (endParam 1) := by
  rw [b00Point_eq_A0_image]
  change a0Map (kernelPoint 91) = a0Map (rootArcStablePoint 21 (endParam 1))
  apply congrArg a0Map
  apply Subtype.ext
  rw [rootArcStablePoint_val,rootArcHomeomorph_endpoints]
  have hm : rootArcEndMask 21 1 = xMask := by decide
  rw [hm]
  exact congrArg Subtype.val kernel91_eq_periodicPlanePoint

theorem endpointY_eq_arc23_left :
    endpointY = mappedRootArc b0110Map 23 (endParam 0) := by
  change b0110Map (kernelPoint 92) = b0110Map (rootArcStablePoint 23 (endParam 0))
  apply congrArg b0110Map
  apply Subtype.ext
  rw [rootArcStablePoint_val,rootArcHomeomorph_endpoints]
  have hm : rootArcEndMask 23 0 = yMask := by decide
  rw [hm]
  exact congrArg Subtype.val kernel92_eq_periodicPlanePoint

/- The exact original Common point bank supplies whole shifted-colour
   membership at X.  Point numerators alone do not supply membership. -/
private theorem x_zero_memberships :
    (kernelPoint 91 : R4)-proj (rootAt 9) ∈ Coloured.tile 0 ∧
    (kernelPoint 91 : R4)-proj (rootAt 10) ∈ Coloured.tile 0 := by
  have hx := Coloured.Common.contactPoint_mem 331 (by decide)
  have he : Coloured.Common.contactPoint 331 = (kernelPoint 91 : R4) := by
    change Coloured.Kernel.rationalPoint (Coloured.Common.Data.pointNum 331) =
      Coloured.Kernel.rationalPoint (Coloured.Kernel.witnessNum 91)
    exact congrArg Coloured.Kernel.rationalPoint
      (by decide : Coloured.Common.Data.pointNum 331 = Coloured.Kernel.witnessNum 91)
  rw [he] at hx
  exact ⟨hx.2 (0,rootAt 9) (by decide),hx.2 (0,rootAt 10) (by decide)⟩

private theorem shifted_zero_pair_rejected (r s : Fin 12)
    (hc : Coloured.Kernel.carryVector 2 = rootAt s-rootAt r)
    {x : R4} (hr : x-proj (rootAt r) ∈ Coloured.tile 0)
    (hs : x-proj (rootAt s) ∈ Coloured.tile 0) : False := by
  have hp : x-proj (rootAt r) ∈
      Coloured.pairSet (Coloured.Kernel.state (0,2,0)) := by
    refine ⟨hr,?_⟩
    have he : x-proj (rootAt r)-proj (Coloured.Kernel.carryVector 2) =
        x-proj (rootAt s) := by rw [hc,proj_sub]; abel
    change x-proj (rootAt r)-proj (Coloured.Kernel.carryVector 2) ∈ Coloured.tile 0
    rw [he]
    exact hs
  rw [Coloured.Kernel.pair_empty_of_rank_pos (0,2,0) (by decide)] at hp
  exact hp.elim

def avoidShiftedColourZero (q : Z4) : Set stablePlane :=
  {x | (x : R4)-latticeVec q ∉ Coloured.tile 0}

theorem avoidShiftedColourZero_isOpen (q : Z4) : IsOpen (avoidShiftedColourZero q) :=
  (Coloured.tile_compact 0).isClosed.isOpen_compl.preimage
    (continuous_subtype_val.sub continuous_const)

private theorem x_avoids_root3_zero : kernelPoint 91 ∈ avoidShiftedColourZero (rootAt 3) := by
  intro hh
  have hs : (kernelPoint 91 : R4)-proj (rootAt 3) ∈ Coloured.tile 0 := by
    simpa only [proj_on_a3 (rootAt_a3 3)] using hh
  exact shifted_zero_pair_rejected 9 3 (by decide) x_zero_memberships.1 hs

private theorem x_avoids_root5_zero : kernelPoint 91 ∈ avoidShiftedColourZero (rootAt 5) := by
  intro hh
  have hs : (kernelPoint 91 : R4)-proj (rootAt 5) ∈ Coloured.tile 0 := by
    simpa only [proj_on_a3 (rootAt_a3 5)] using hh
  exact shifted_zero_pair_rejected 10 5 (by decide) x_zero_memberships.2 hs

/- Whole-map affine frames.  Every long word below begins with B; all
   infinite tails of its complete return-colour tile are retained. -/
private theorem frame_return (short long : OriginalStopping.Blocks)
    (q : Z4) (c : Coloured.Colour)
    (hlen : (word long).length = (word short).length+(word [c]).length)
    (hshift : wordShift (word long) = wordShift (word short) +
      (integerM^[(word short).length]) (q+wordShift (word [c])))
    (x : stablePlane) :
    wordHomeomorph (word long) x =
      wordHomeomorph (word short)
        (planeLatticeShift q (wordHomeomorph (word [c]) x)) := by
  apply Subtype.ext
  rw [wordHomeomorph_formula,wordHomeomorph_formula]
  change proj (wordShift (word long))+(H^[(word long).length]) (x : R4) =
    proj (wordShift (word short))+(H^[(word short).length])
      (proj q+(wordHomeomorph (word [c]) x : R4))
  rw [wordHomeomorph_formula]
  calc
    _ = (proj (wordShift (word short))+
        (H^[(word short).length]) (proj (q+wordShift (word [c]))))+
        (H^[(word short).length]) ((H^[(word [c]).length]) (x : R4)) := by
      rw [hlen,hshift,proj_add,iterate_proj,Function.iterate_add_apply]
    _ = _ := by simp only [proj_add,iterate_add,add_assoc]

theorem x_root3_nonzero_colour_frame (c : Fin 3) (x : stablePlane) :
    wordHomeomorph (word (bBlocks ++ [0,2,c.castSucc])) x =
      a0Map (planeLatticeShift (rootAt 3) (wordHomeomorph (word [c.succ]) x)) := by
  have hl : ∀ c : Fin 3, (word (bBlocks ++ [0,2,c.castSucc])).length =
      (word a0Blocks).length+(word [c.succ]).length := by decide
  have hs : ∀ c : Fin 3, wordShift (word (bBlocks ++ [0,2,c.castSucc])) =
      wordShift (word a0Blocks)+(integerM^[(word a0Blocks).length])
        (rootAt 3+wordShift (word [c.succ])) := by decide
  exact frame_return _ _ _ _ (hl c) (hs c) x

theorem x_root5_nonzero_colour_frame (c : Fin 3) (x : stablePlane) :
    wordHomeomorph (word (bBlocks ++ [3,c.castSucc])) x =
      a0Map (planeLatticeShift (rootAt 5) (wordHomeomorph (word [c.succ]) x)) := by
  have hl : ∀ c : Fin 3, (word (bBlocks ++ [3,c.castSucc])).length =
      (word a0Blocks).length+(word [c.succ]).length := by decide
  have hs : ∀ c : Fin 3, wordShift (word (bBlocks ++ [3,c.castSucc])) =
      wordShift (word a0Blocks)+(integerM^[(word a0Blocks).length])
        (rootAt 5+wordShift (word [c.succ])) := by decide
  exact frame_return _ _ _ _ (hl c) (hs c) x

theorem x_balanced_whole_frame (x : stablePlane) :
    wordHomeomorph (word (bBlocks ++ [0,0,0])) x =
      a0Map (planeLatticeShift balancedX x) :=
  wordHomeomorph_comp_planeLatticeShift _ _ _ (by decide) (by decide) x

private theorem colour_return_value (c : Coloured.Colour) (x : stablePlane) :
    (wordHomeomorph (word [c]) x : R4) = Coloured.returnMap c.val (x : R4) := by
  fin_cases c <;> simp [word,returnWord,wordHomeomorph_val,affineWord,digitMap,
    Coloured.returnMap]

private theorem shifted_colour_representation (q : Z4) (hq : IsA3 q)
    (c : Coloured.Colour) (x : stablePlane)
    (hx : (x : R4)-latticeVec q ∈ Coloured.tile c) :
    ∃ z : stablePlane, z ∈ planeTranslate 0 ∧
      x = planeLatticeShift q (wordHomeomorph (word [c]) z) := by
  obtain ⟨z,hz,he⟩ := hx
  let zp : stablePlane := ⟨z,originalTile_subset_plane hz⟩
  refine ⟨zp,?_,?_⟩
  · simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hz
  · apply Subtype.ext
    change (x : R4) = proj q+(wordHomeomorph (word [c]) zp : R4)
    rw [proj_on_a3 hq,colour_return_value]
    change Coloured.returnMap c.val z = (x : R4)-latticeVec q at he
    rw [he]
    abel

private theorem word_cell_point (blocks : OriginalStopping.Blocks)
    {x : stablePlane} (hx : x ∈ planeTranslate 0) :
    wordHomeomorph (word blocks) x ∈ planeCell blocks := by
  rw [planeCell_eq_homeomorph_image]
  exact ⟨x,hx,rfl⟩

theorem x_root3_nonzero_colour_whole_subset_B (c : Fin 3) :
    a0Map '' {x : stablePlane |
      (x : R4)-latticeVec (rootAt 3) ∈ Coloured.tile c.succ} ⊆ B := by
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨z,hz,rfl⟩ := shifted_colour_representation (rootAt 3) (rootAt_a3 3) c.succ x hx
  rw [← x_root3_nonzero_colour_frame]
  exact R148ActualCofinalStoppingCores.planeCell_append_subset bBlocks [0,2,c.castSucc]
    (word_cell_point _ hz)

theorem x_root5_nonzero_colour_whole_subset_B (c : Fin 3) :
    a0Map '' {x : stablePlane |
      (x : R4)-latticeVec (rootAt 5) ∈ Coloured.tile c.succ} ⊆ B := by
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨z,hz,rfl⟩ := shifted_colour_representation (rootAt 5) (rootAt_a3 5) c.succ x hx
  rw [← x_root5_nonzero_colour_frame]
  exact R148ActualCofinalStoppingCores.planeCell_append_subset bBlocks [3,c.castSucc]
    (word_cell_point _ hz)

theorem x_balanced_whole_tile_subset_B :
    a0Map '' planeTranslate balancedX ⊆ B := by
  rintro y ⟨x,hx,rfl⟩
  rw [← planeLatticeShift_tile (by decide : IsA3 balancedX)] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  rw [← x_balanced_whole_frame]
  exact R148ActualCofinalStoppingCores.planeCell_append_subset bBlocks [0,0,0]
    (word_cell_point _ hz)

private theorem shifted_nonzero_colour {q : Z4} {x : stablePlane}
    (hx : x ∈ planeTranslate q) (h0 : x ∈ avoidShiftedColourZero q) :
    ∃ c : Fin 3, (x : R4)-latticeVec q ∈ Coloured.tile c.succ := by
  change (x : R4)-latticeVec q ∈ originalTile at hx
  rw [← Coloured.tiles_cover] at hx
  obtain ⟨c,hc⟩ := mem_iUnion.mp hx
  fin_cases c
  · exact (h0 hc).elim
  · exact ⟨0,hc⟩
  · exact ⟨1,hc⟩
  · exact ⟨2,hc⟩

def xSelectedRegion : Set stablePlane :=
  starExclusiveRegion xMask ∩
    (avoidShiftedColourZero (rootAt 3) ∩ avoidShiftedColourZero (rootAt 5))

theorem xSelectedRegion_isOpen : IsOpen xSelectedRegion :=
  (starExclusiveRegion_isOpen xMask).inter
    ((avoidShiftedColourZero_isOpen (rootAt 3)).inter
      (avoidShiftedColourZero_isOpen (rootAt 5)))

theorem kernel91_mem_xSelectedRegion : kernelPoint 91 ∈ xSelectedRegion := by
  refine ⟨?_,x_avoids_root3_zero,x_avoids_root5_zero⟩
  rw [kernel91_eq_periodicPlanePoint]
  exact periodicPlanePoint_mem_exclusive xMask xMask_nontrivial

theorem xSelectedRegion_image_subset : a0Map '' xSelectedRegion ⊆ A ∪ B := by
  rintro y ⟨x,⟨hxS,hx3,hx5⟩,rfl⟩
  obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (starExclusiveRegion_subset_star xMask hxS)
  rw [x_complete_star] at hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (R148ActualCofinalStoppingCores.planeCell_append_subset aBlocks [0]
      (word_cell_point _ hxq))
  · obtain ⟨c,hc⟩ := shifted_nonzero_colour hxq hx3
    exact Or.inr (x_root3_nonzero_colour_whole_subset_B c ⟨x,hc,rfl⟩)
  · obtain ⟨c,hc⟩ := shifted_nonzero_colour hxq hx5
    exact Or.inr (x_root5_nonzero_colour_whole_subset_B c ⟨x,hc,rfl⟩)
  · exact Or.inr (x_balanced_whole_tile_subset_B ⟨x,hxq,rfl⟩)
  · rw [← planeLatticeShift_tile (rootAt_a3 9)] at hxq
    obtain ⟨z,hz,rfl⟩ := hxq
    change wordHomeomorph (word a0Blocks) (planeLatticeShift (rootAt 9) z) ∈ A ∪ B
    rw [← a0_frame_root9]
    exact Or.inr (R148ActualCofinalStoppingCores.planeCell_append_subset bBlocks [0,1]
      (word_cell_point _ hz))
  · rw [← planeLatticeShift_tile (rootAt_a3 10)] at hxq
    obtain ⟨z,hz,rfl⟩ := hxq
    change wordHomeomorph (word a0Blocks) (planeLatticeShift (rootAt 10) z) ∈ A ∪ B
    rw [← a0_frame_root10]
    exact Or.inr (R148ActualCofinalStoppingCores.planeCell_append_subset bBlocks [2]
      (word_cell_point _ hz))

/- Y's four WHOLE tiles.  Only the unequal-depth root10/root11 tiles
   require their already-proved all-tail zero-colour neighbourhoods. -/
private theorem kernel92_mem_root10 : (kernelPoint 92 : R4) ∈ rootContact 10 := by
  refine ⟨kernelPoint_mem_original_tile 92,?_⟩
  change (kernelPoint 92 : R4) ∈ translatedTile (rootAt 10)
  rw [kernel92_eq_periodicPlanePoint]
  exact (periodicPoint_tile_iff yMask_nontrivial (rootAt_a3 10)).mpr (by decide)

private theorem kernel92_mem_root11 : (kernelPoint 92 : R4) ∈ rootContact 11 := by
  refine ⟨kernelPoint_mem_original_tile 92,?_⟩
  change (kernelPoint 92 : R4) ∈ translatedTile (rootAt 11)
  rw [kernel92_eq_periodicPlanePoint]
  exact (periodicPoint_tile_iff yMask_nontrivial (rootAt_a3 11)).mpr (by decide)

private theorem tile_zero_of_not_nonzeroColours {x : R4}
    (hx : x ∈ originalTile) (hnot : x ∉ nonzeroColours) : x ∈ Coloured.tile 0 := by
  rw [← Coloured.tiles_cover] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  fin_cases i
  · exact hi
  · exact (hnot (mem_iUnion.mpr ⟨(0 : Fin 3),hi⟩)).elim
  · exact (hnot (mem_iUnion.mpr ⟨(1 : Fin 3),hi⟩)).elim
  · exact (hnot (mem_iUnion.mpr ⟨(2 : Fin 3),hi⟩)).elim

private theorem shifted_zero_representation (r : Fin 12) (y : stablePlane)
    (hy : (y : R4)-latticeVec (rootAt r) ∈ Coloured.tile 0) :
    ∃ z : stablePlane, z ∈ planeTranslate 0 ∧
      y = planeLatticeShift (rootAt r) (planeBranch 0 z) := by
  obtain ⟨z,hz,he⟩ := hy
  let zp : stablePlane := ⟨z,originalTile_subset_plane hz⟩
  refine ⟨zp,?_,?_⟩
  · simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hz
  · apply Subtype.ext
    change (y : R4) = proj (rootAt r)+(proj 0+H z)
    rw [proj_zero,zero_add,proj_on_a3 (rootAt_a3 r)]
    change H z = (y : R4)-latticeVec (rootAt r) at he
    rw [he]
    abel

private theorem y_root10_zero_whole_subset_A {x : stablePlane}
    (hx : (x : R4)-latticeVec (rootAt 10) ∈ Coloured.tile 0) : b0110Map x ∈ A := by
  obtain ⟨z,hz,rfl⟩ := shifted_zero_representation 10 x hx
  change wordHomeomorph (word b0110Blocks) (planeLatticeShift (rootAt 10) (planeBranch 0 z)) ∈ A
  rw [b0110_shifted_root10_zero_frame]
  have hz1 : wordHomeomorph (word [1]) z ∈ planeTranslate 0 :=
    planeCylinder_subset_tile _ ((wordHomeomorph_image_tile _).subset ⟨z,hz,rfl⟩)
  exact R148ActualCofinalStoppingCores.planeCell_append_subset aBlocks [0]
    (word_cell_point _ hz1)

private theorem y_root11_zero_whole_subset_A {x : stablePlane}
    (hx : (x : R4)-latticeVec (rootAt 11) ∈ Coloured.tile 0) : b0110Map x ∈ A := by
  obtain ⟨z,hz,rfl⟩ := shifted_zero_representation 11 x hx
  change wordHomeomorph (word b0110Blocks) (planeLatticeShift (rootAt 11) (planeBranch 0 z)) ∈ A
  rw [b0110_shifted_root11_zero_frame]
  exact R148ActualCofinalStoppingCores.planeCell_append_subset aBlocks [2]
    (word_cell_point _ hz)

def ySelectedRegion : Set stablePlane :=
  starExclusiveRegion yMask ∩
    (shiftedZeroColourRegion 10 ∩ shiftedZeroColourRegion 11)

theorem ySelectedRegion_isOpen : IsOpen ySelectedRegion :=
  (starExclusiveRegion_isOpen yMask).inter
    ((shiftedZeroColourRegion_isOpen 10).inter (shiftedZeroColourRegion_isOpen 11))

theorem kernel92_mem_ySelectedRegion : kernelPoint 92 ∈ ySelectedRegion := by
  refine ⟨?_,?_,?_⟩
  · rw [kernel92_eq_periodicPlanePoint]
    exact periodicPlanePoint_mem_exclusive yMask yMask_nontrivial
  · exact root10_shift_avoids_nonzeroColours ⟨(kernelPoint 92 : R4),kernel92_mem_root10⟩
  · exact root11_shift_avoids_nonzeroColours ⟨(kernelPoint 92 : R4),kernel92_mem_root11⟩

theorem ySelectedRegion_image_subset : b0110Map '' ySelectedRegion ⊆ A ∪ B := by
  rintro y ⟨x,⟨hxS,hx10,hx11⟩,rfl⟩
  obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (starExclusiveRegion_subset_star yMask hxS)
  rw [y_complete_star] at hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact Or.inr (R148ActualCofinalStoppingCores.planeCell_append_subset bBlocks [0,2]
      (word_cell_point _ hxq))
  · exact Or.inr (b0110_whole_root9_tile_subset ⟨x,hxq,rfl⟩)
  · exact Or.inl (y_root10_zero_whole_subset_A
      (tile_zero_of_not_nonzeroColours hxq hx10))
  · exact Or.inl (y_root11_zero_whole_subset_A
      (tile_zero_of_not_nonzeroColours hxq hx11))

/- Unconditional selected-open-neighbourhood certificates in the SAME
   ambient stable plane and the SAME complete A/B carriers. -/
theorem b00Point_selected_open_neighborhood :
    ∃ N : Set stablePlane, IsOpen N ∧ b00Point ∈ N ∧ N ⊆ A ∪ B := by
  refine ⟨a0Map '' xSelectedRegion,a0Map.isOpenMap _ xSelectedRegion_isOpen,?_,
    xSelectedRegion_image_subset⟩
  refine ⟨kernelPoint 91,kernel91_mem_xSelectedRegion,?_⟩
  exact b00Point_eq_A0_image.symm

theorem endpointY_selected_open_neighborhood :
    ∃ N : Set stablePlane, IsOpen N ∧ endpointY ∈ N ∧ N ⊆ A ∪ B :=
  ⟨b0110Map '' ySelectedRegion,b0110Map.isOpenMap _ ySelectedRegion_isOpen,
    ⟨kernelPoint 92,kernel92_mem_ySelectedRegion,rfl⟩,ySelectedRegion_image_subset⟩

theorem b00Point_mem_interior_pair : b00Point ∈ interior (A ∪ B) := by
  obtain ⟨N,hN,hx,hsub⟩ := b00Point_selected_open_neighborhood
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hN.mem_nhds hx) hsub)

theorem endpointY_mem_interior_pair : endpointY ∈ interior (A ∪ B) := by
  obtain ⟨N,hN,hy,hsub⟩ := endpointY_selected_open_neighborhood
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hN.mem_nhds hy) hsub)

theorem endpointY_mem_D2_inter_D3 : endpointY ∈ D2 ∩ D3 := by
  rw [D2_inter_D3_whole]
  refine ⟨kernelPoint 92,?_,rfl⟩
  change (kernelPoint 92 : R4) ∈ rootJointSet {10,11}
  rw [rootJoint_pair_mem]
  exact ⟨kernel92_mem_root10.1,kernel92_mem_root10.2,kernel92_mem_root11.2⟩

theorem b00Point_mem_G : b00Point ∈ PortG :=
  ⟨D1_subset_F b00Point_mem_D1,b00Point_mem_interior_pair⟩

theorem endpointY_mem_G : endpointY ∈ PortG :=
  ⟨D2_subset_F endpointY_mem_D2_inter_D3.1,endpointY_mem_interior_pair⟩

end RauzyN4.R148ActualRecursivePortEndpointNeighborhoods

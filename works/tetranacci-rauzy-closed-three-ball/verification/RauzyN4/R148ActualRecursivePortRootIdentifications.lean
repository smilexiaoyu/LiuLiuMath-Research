import RauzyN4.R148ActualRecursivePortDecomposition
import RauzyN4.R148CompoundRootCovers
import Mathlib.Tactic

/-!
UNVERIFIED_BY_NATIVE_WORKER

Whole-set root identifications for the four literal recursive-port pieces.
Unequal prefix lengths are retained: each mixed overlap is first normalized
to T intersected with a translate of H(T), then classified using every
original coloured tile.  Genuine complete parent recurrences and the actual
root covers include all infinite addresses and absorbed finite aliases.
No root identity, disk chart, connectedness, or pruning certificate is an
input to any of the four final identifications.  No claim about the open
restriction G, intrinsic disk interiors lying in G, or local pi1 is made.
-/

noncomputable section
open Set Topology
namespace RauzyN4.R148ActualRecursivePortRootIdentifications
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine
open Coloured.Common

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def planeRoot (r : Fin 12) : Set stablePlane :=
  Subtype.val ⁻¹' rootContact r

def planeParent (p : OccurrenceData.ParentId) : Set stablePlane :=
  Subtype.val ⁻¹' Parents.K p

def planeBranch (q : Z4) (x : stablePlane) : stablePlane :=
  ⟨branchAffine q (x : R4), by
    change total (proj q + H (x : R4)) = 0
    have hP : total (proj q) = 0 := total_P _
    have hH : total (H (x : R4)) = 0 := H_mem_plane _
    rw [total_add,hP,hH,add_zero]⟩

@[simp] theorem planeBranch_val (q : Z4) (x : stablePlane) :
    (planeBranch q x : R4) = branchAffine q (x : R4) := rfl

/- The precise one-layer mixed carrier.  Colour zero is literally H(T). -/
def mixedOverlap (c : Fin 37) : Set stablePlane :=
  {x | (x : R4) ∈ originalTile ∧
    (x : R4) - proj (Coloured.Kernel.carryVector c) ∈ Coloured.tile 0}

def planePair (i : Coloured.Colour) (c : Fin 37) (j : Coloured.Colour) :
    Set stablePlane :=
  Subtype.val ⁻¹' Coloured.pairSet (Coloured.Kernel.state (i,c,j))

theorem mixedOverlap_whole_coloured_cover (c : Fin 37) :
    mixedOverlap c = ⋃ i : Coloured.Colour, planePair i c 0 := by
  ext x
  constructor
  · intro hx
    have ht := hx.1
    rw [← Coloured.tiles_cover] at ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨i,hi,hx.2⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨Coloured.tile_subset i hi.1,hi.2⟩

/- The integer shift certificate normalizes the WHOLE ambient maps. -/
theorem wordHomeomorph_comp_planeBranch (short long : PairWord) (q : Z4)
    (hlen : long.length = short.length + 1)
    (hshift : wordShift long =
      wordShift short + (integerM^[short.length]) q) (x : stablePlane) :
    wordHomeomorph long x = wordHomeomorph short (planeBranch q x) := by
  apply Subtype.ext
  rw [wordHomeomorph_formula,wordHomeomorph_formula]
  change proj (wordShift long) + (H^[long.length]) (x : R4) =
    proj (wordShift short) + (H^[short.length]) (proj q + H (x : R4))
  calc
    _ = (proj (wordShift short) + (H^[short.length]) (proj q)) +
        (H^[short.length]) (H (x : R4)) := by
      rw [hlen,hshift,proj_add,iterate_proj,Function.iterate_succ_apply]
    _ = _ := by rw [iterate_add]; abel

theorem normalized_whole_intersection (short long : OriginalStopping.Blocks)
    (c : Fin 37)
    (hlen : (word long).length = (word short).length + 1)
    (hshift : wordShift (word long) = wordShift (word short) +
      (integerM^[(word short).length]) (Coloured.Kernel.carryVector c)) :
    planeCell short ∩ planeCell long =
      wordHomeomorph (word short) '' mixedOverlap c := by
  rw [planeCell_eq_homeomorph_image short,planeCell_eq_homeomorph_image long]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y,hy,hys⟩ := hx.1
    obtain ⟨z,hz,hzl⟩ := hx.2
    have hyb : y = planeBranch (Coloured.Kernel.carryVector c) z :=
      (wordHomeomorph (word short)).injective
        ((hys.trans hzl.symm).trans
          (wordHomeomorph_comp_planeBranch _ _ _ hlen hshift z))
    refine ⟨y,?_,hys⟩
    constructor
    · simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hy
    · rw [hyb]
      change proj (Coloured.Kernel.carryVector c) + H (z : R4) -
        proj (Coloured.Kernel.carryVector c) ∈ H '' originalTile
      rw [add_sub_cancel_left]
      refine ⟨(z : R4),?_,rfl⟩
      simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hz
  · rintro x ⟨y,hy,rfl⟩
    constructor
    · refine ⟨y,?_,rfl⟩
      simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hy.1
    · obtain ⟨z,hz,he⟩ := hy.2
      let zp : stablePlane := ⟨z,originalTile_subset_plane hz⟩
      have he' : H z = (y : R4) - proj (Coloured.Kernel.carryVector c) := he
      have hzy : planeBranch (Coloured.Kernel.carryVector c) zp = y := by
        apply Subtype.ext
        change proj (Coloured.Kernel.carryVector c) + H z = (y : R4)
        rw [he']
        abel
      refine ⟨zp,?_,?_⟩
      · simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hz
      · exact (wordHomeomorph_comp_planeBranch _ _ _ hlen hshift zp).trans
          (congrArg (wordHomeomorph (word short)) hzy)

/- Complete finite certificates, with no equal-length shortcut. -/
theorem normalization_shifts :
    Coloured.Kernel.carryVector 23 = ![0,1,-1,0] ∧
    Coloured.Kernel.carryVector 29 = ![1,-1,0,1] ∧
    Coloured.Kernel.carryVector 34 = ![1,0,0,-1] ∧
    Coloured.Kernel.carryVector 25 = ![0,1,0,-1] := by decide

theorem D1_normalized_whole :
    D1 = wordHomeomorph (word aBlocks) '' mixedOverlap 23 := by
  exact normalized_whole_intersection aBlocks b010Blocks 23
    (by decide) (by decide)

theorem D2_normalized_whole :
    D2 = wordHomeomorph (word a0Blocks) '' mixedOverlap 29 := by
  exact normalized_whole_intersection a0Blocks b0110Blocks 29
    (by decide) (by decide)

theorem D3_normalized_whole :
    D3 = wordHomeomorph (word b0110Blocks) '' mixedOverlap 34 := by
  change planeCell a110Blocks ∩ planeCell b0110Blocks = _
  rw [inter_comm]
  exact normalized_whole_intersection b0110Blocks a110Blocks 34
    (by decide) (by decide)

theorem D4_normalized_whole :
    D4 = wordHomeomorph (word aBlocks) '' mixedOverlap 25 := by
  exact normalized_whole_intersection aBlocks b110Blocks 25
    (by decide) (by decide)

/- A two-placement family is the actual complete coloured pair set. -/
private theorem parent_eq_pair (p : OccurrenceData.ParentId)
    (i j : Coloured.Colour) (c : Fin 37)
    (hc : Coloured.Common.Data.config (OccurrenceData.parentId p) =
      [(i,0),(j,Coloured.Kernel.carryVector c)]) :
    Parents.K p = Coloured.pairSet (Coloured.Kernel.state (i,c,j)) := by
  change realize (Coloured.Common.Data.config (OccurrenceData.parentId p)) = _
  rw [hc]
  ext x
  constructor
  · intro hx
    constructor
    · simpa only [Coloured.Kernel.state,proj_zero,sub_zero] using hx.2 (i,0) (by simp)
    · exact hx.2 (j,Coloured.Kernel.carryVector c) (by simp)
  · intro hx
    refine ⟨originalTile_subset_plane (Coloured.tile_subset i hx.1),?_⟩
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · simpa only [Coloured.Kernel.state,proj_zero,sub_zero] using hx.1
    · exact hx.2

theorem actual_parent_pair_bindings :
    Parents.K 10 = Coloured.pairSet (Coloured.Kernel.state (0,23,0)) ∧
    Parents.K 23 = Coloured.pairSet (Coloured.Kernel.state (1,29,0)) ∧
    Parents.K 27 = Coloured.pairSet (Coloured.Kernel.state (1,34,0)) ∧
    Parents.K 34 = Coloured.pairSet (Coloured.Kernel.state (2,34,0)) ∧
    Parents.K 37 = Coloured.pairSet (Coloured.Kernel.state (3,34,0)) ∧
    Parents.K 13 = Coloured.pairSet (Coloured.Kernel.state (0,25,0)) := by
  refine ⟨parent_eq_pair 10 0 0 23 (by decide),
    parent_eq_pair 23 1 0 29 (by decide),
    parent_eq_pair 27 1 0 34 (by decide),
    parent_eq_pair 34 2 0 34 (by decide),
    parent_eq_pair 37 3 0 34 (by decide),
    parent_eq_pair 13 0 0 25 (by decide)⟩

private theorem planePair_empty_of_rank_pos (i : Coloured.Colour) (c : Fin 37)
    (j : Coloured.Colour) (hr : 0 < Coloured.Kernel.rank (i,c,j)) :
    planePair i c j = ∅ := by
  unfold planePair
  rw [Coloured.Kernel.pair_empty_of_rank_pos _ hr]
  exact preimage_empty

theorem mixedOverlap23_eq_parent10 : mixedOverlap 23 = planeParent 10 := by
  rw [mixedOverlap_whole_coloured_cover]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    fin_cases i <;> dsimp only at hi
    · change (x : R4) ∈ Parents.K 10
      rw [actual_parent_pair_bindings.1]
      exact hi
    · have hi' : x ∈ planePair 1 23 0 := hi
      rw [planePair_empty_of_rank_pos 1 23 0 (by decide)] at hi'
      exact hi'.elim
    · have hi' : x ∈ planePair 2 23 0 := hi
      rw [planePair_empty_of_rank_pos 2 23 0 (by decide)] at hi'
      exact hi'.elim
    · have hi' : x ∈ planePair 3 23 0 := hi
      rw [planePair_empty_of_rank_pos 3 23 0 (by decide)] at hi'
      exact hi'.elim
  · intro hx
    apply mem_iUnion.mpr
    refine ⟨0,?_⟩
    change (x : R4) ∈ Parents.K 10 at hx
    rw [actual_parent_pair_bindings.1] at hx
    exact hx

theorem mixedOverlap29_eq_parent23 : mixedOverlap 29 = planeParent 23 := by
  rw [mixedOverlap_whole_coloured_cover]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    fin_cases i <;> dsimp only at hi
    · have hi' : x ∈ planePair 0 29 0 := hi
      rw [planePair_empty_of_rank_pos 0 29 0 (by decide)] at hi'
      exact hi'.elim
    · change (x : R4) ∈ Parents.K 23
      rw [actual_parent_pair_bindings.2.1]
      exact hi
    · have hi' : x ∈ planePair 2 29 0 := hi
      rw [planePair_empty_of_rank_pos 2 29 0 (by decide)] at hi'
      exact hi'.elim
    · have hi' : x ∈ planePair 3 29 0 := hi
      rw [planePair_empty_of_rank_pos 3 29 0 (by decide)] at hi'
      exact hi'.elim
  · intro hx
    apply mem_iUnion.mpr
    refine ⟨1,?_⟩
    change (x : R4) ∈ Parents.K 23 at hx
    rw [actual_parent_pair_bindings.2.1] at hx
    exact hx

theorem mixedOverlap34_eq_three_parents :
    mixedOverlap 34 = planeParent 27 ∪ (planeParent 34 ∪ planeParent 37) := by
  rw [mixedOverlap_whole_coloured_cover]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    fin_cases i <;> dsimp only at hi
    · have hi' : x ∈ planePair 0 34 0 := hi
      rw [planePair_empty_of_rank_pos 0 34 0 (by decide)] at hi'
      exact hi'.elim
    · apply Or.inl
      change (x : R4) ∈ Parents.K 27
      rw [actual_parent_pair_bindings.2.2.1]
      exact hi
    · apply Or.inr
      apply Or.inl
      change (x : R4) ∈ Parents.K 34
      rw [actual_parent_pair_bindings.2.2.2.1]
      exact hi
    · apply Or.inr
      apply Or.inr
      change (x : R4) ∈ Parents.K 37
      rw [actual_parent_pair_bindings.2.2.2.2.1]
      exact hi
  · intro hx
    rcases hx with hx | hx | hx
    · apply mem_iUnion.mpr
      refine ⟨1,?_⟩
      change (x : R4) ∈ Parents.K 27 at hx
      rw [actual_parent_pair_bindings.2.2.1] at hx
      exact hx
    · apply mem_iUnion.mpr
      refine ⟨2,?_⟩
      change (x : R4) ∈ Parents.K 34 at hx
      rw [actual_parent_pair_bindings.2.2.2.1] at hx
      exact hx
    · apply mem_iUnion.mpr
      refine ⟨3,?_⟩
      change (x : R4) ∈ Parents.K 37 at hx
      rw [actual_parent_pair_bindings.2.2.2.2.1] at hx
      exact hx

theorem mixedOverlap25_eq_parent13 : mixedOverlap 25 = planeParent 13 := by
  rw [mixedOverlap_whole_coloured_cover]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    fin_cases i <;> dsimp only at hi
    · change (x : R4) ∈ Parents.K 13
      rw [actual_parent_pair_bindings.2.2.2.2.2]
      exact hi
    · have hi' : x ∈ planePair 1 25 0 := hi
      rw [planePair_empty_of_rank_pos 1 25 0 (by decide)] at hi'
      exact hi'.elim
    · have hi' : x ∈ planePair 2 25 0 := hi
      rw [planePair_empty_of_rank_pos 2 25 0 (by decide)] at hi'
      exact hi'.elim
    · have hi' : x ∈ planePair 3 25 0 := hi
      rw [planePair_empty_of_rank_pos 3 25 0 (by decide)] at hi'
      exact hi'.elim
  · intro hx
    apply mem_iUnion.mpr
    refine ⟨0,?_⟩
    change (x : R4) ∈ Parents.K 13 at hx
    rw [actual_parent_pair_bindings.2.2.2.2.2] at hx
    exact hx

/- The previously complete parent/root identifications, used literally. -/
private theorem branch_zero_map : branchAffine (0 : Z4) = H := by
  funext x
  simp only [branchAffine,proj_zero,zero_add]

theorem K10_eq_branch_zero_root9 :
    Parents.K 10 = branchAffine 0 '' rootContact 9 := by
  rw [branch_zero_map]
  have h := Parents.directCore_image (1 : Fin 4)
  change Parents.K 10 = H '' coreSet 4 at h
  have hc : coreSet 4 = rootContact 9 := Noncut.baseCore_eq_root 3
  rwa [hc] at h

theorem K13_eq_branch_zero_root10 :
    Parents.K 13 = branchAffine 0 '' rootContact 10 := by
  rw [branch_zero_map]
  have h := Parents.directCore_image (2 : Fin 4)
  change Parents.K 13 = H '' coreSet 7 at h
  have hc : coreSet 7 = rootContact 10 := Noncut.baseCore_eq_root 4
  rwa [hc] at h

/- K23 has two complete children.  The repeated slots and all original
   absorbed finite exits in K_equation are retained, just as for K13. -/
theorem K23_complete_two_child_image :
    Parents.K 23 = branchAffine (Coloured.Kernel.carryVector 29) ''
      (Parents.K 25 ∪ Parents.K 32) := by
  have hz : ∀ j : Fin 5, Parents.label 23 j = Coloured.Kernel.carryVector 29 := by
    intro j
    fin_cases j <;> decide
  have he (j : Fin 5) : Parents.piece 23 j =
      branchAffine (Coloured.Kernel.carryVector 29) ''
        Parents.K (ParentData.childParent 23 j) := by
    rw [Parents.piece,hz j]
  rw [Parents.K_equation]
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rw [he j] at hj
    obtain ⟨y,hy,hxy⟩ := hj
    refine ⟨y,?_,hxy⟩
    fin_cases j
    · exact Or.inl hy
    · exact Or.inr hy
    · exact Or.inl hy
    · exact Or.inl hy
    · exact Or.inl hy
  · rintro ⟨y,hy,hxy⟩
    rcases hy with hy | hy
    · apply mem_iUnion.mpr
      refine ⟨(0 : Fin 5),?_⟩
      rw [he]
      exact ⟨y,hy,hxy⟩
    · apply mem_iUnion.mpr
      refine ⟨(1 : Fin 5),?_⟩
      rw [he]
      exact ⟨y,hy,hxy⟩

theorem K23_eq_branch_root10 :
    Parents.K 23 = branchAffine (Coloured.Kernel.carryVector 29) ''
      rootContact 10 := by
  rw [K23_complete_two_child_image,R148CompoundRootCovers.K25_union_K32_eq_root10]

private theorem plane_preimage_branch_image (S : Set R4) (hS : S ⊆ stablePlane)
    (q : Z4) :
    Subtype.val ⁻¹' (branchAffine q '' S) =
      planeBranch q '' (Subtype.val ⁻¹' S : Set stablePlane) := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    let yp : stablePlane := ⟨y,hS hy⟩
    refine ⟨yp,hy,?_⟩
    apply Subtype.ext
    exact he
  · rintro ⟨y,hy,he⟩
    exact ⟨(y : R4),hy,congrArg Subtype.val he⟩

theorem mixedOverlap23_eq_plane_root_image :
    mixedOverlap 23 = planeBranch 0 '' planeRoot 9 := by
  rw [mixedOverlap23_eq_parent10,planeParent,K10_eq_branch_zero_root9]
  exact plane_preimage_branch_image (rootContact 9)
    (R148AffineRootMemberBoundary.rootContact_subset_plane 9) 0

theorem mixedOverlap29_eq_plane_root_image :
    mixedOverlap 29 = planeBranch (Coloured.Kernel.carryVector 29) '' planeRoot 10 := by
  rw [mixedOverlap29_eq_parent23,planeParent,K23_eq_branch_root10]
  exact plane_preimage_branch_image (rootContact 10)
    (R148AffineRootMemberBoundary.rootContact_subset_plane 10) _

theorem mixedOverlap34_eq_plane_root11 : mixedOverlap 34 = planeRoot 11 := by
  rw [mixedOverlap34_eq_three_parents]
  ext x
  change ((x : R4) ∈ Parents.K 27 ∪ (Parents.K 34 ∪ Parents.K 37)) ↔
    (x : R4) ∈ rootContact 11
  rw [R148CompoundRootCovers.K27_union_K34_union_K37_eq_root11]

theorem mixedOverlap25_eq_plane_root_image :
    mixedOverlap 25 = planeBranch 0 '' planeRoot 10 := by
  rw [mixedOverlap25_eq_parent13,planeParent,K13_eq_branch_zero_root10]
  exact plane_preimage_branch_image (rootContact 10)
    (R148AffineRootMemberBoundary.rootContact_subset_plane 10) 0

private theorem wordHomeomorph_image_planeBranch (short long : PairWord) (q : Z4)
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

/- The four actual complete identities.  No geometry is supplied by a caller. -/
theorem D1_eq_whole_root9_image :
    D1 = wordHomeomorph (word a0Blocks) '' planeRoot 9 := by
  rw [D1_normalized_whole,mixedOverlap23_eq_plane_root_image]
  exact wordHomeomorph_image_planeBranch (word aBlocks) (word a0Blocks) 0
    (planeRoot 9) (by decide) (by decide)

theorem D2_eq_whole_root10_image :
    D2 = wordHomeomorph (word b0110Blocks) '' planeRoot 10 := by
  rw [D2_normalized_whole,mixedOverlap29_eq_plane_root_image]
  exact wordHomeomorph_image_planeBranch (word a0Blocks) (word b0110Blocks)
    (Coloured.Kernel.carryVector 29) (planeRoot 10) (by decide) (by decide)

theorem D3_eq_whole_root11_image :
    D3 = wordHomeomorph (word b0110Blocks) '' planeRoot 11 := by
  rw [D3_normalized_whole,mixedOverlap34_eq_plane_root11]

theorem D4_eq_whole_root10_image :
    D4 = wordHomeomorph (word a0Blocks) '' planeRoot 10 := by
  rw [D4_normalized_whole,mixedOverlap25_eq_plane_root_image]
  exact wordHomeomorph_image_planeBranch (word aBlocks) (word a0Blocks) 0
    (planeRoot 10) (by decide) (by decide)

/- Whole-domain Homeomorphs with their literal original affine values. -/
def rootPlaneHomeomorph (r : Fin 12) : ↥(rootContact r) ≃ₜ ↥(planeRoot r) where
  toFun x := ⟨⟨(x : R4),
    R148AffineRootMemberBoundary.rootContact_subset_plane r x.property⟩,x.property⟩
  invFun x := ⟨((x : stablePlane) : R4),x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def pieceSet : Fin 4 → Set stablePlane := ![D1,D2,D3,D4]
def pieceRoot : Fin 4 → Fin 12 := ![9,10,11,10]
def pieceBlocks : Fin 4 → OriginalStopping.Blocks :=
  ![a0Blocks,b0110Blocks,b0110Blocks,a0Blocks]

theorem all_four_whole_root_images (i : Fin 4) :
    pieceSet i = wordHomeomorph (word (pieceBlocks i)) '' planeRoot (pieceRoot i) := by
  fin_cases i
  · exact D1_eq_whole_root9_image
  · exact D2_eq_whole_root10_image
  · exact D3_eq_whole_root11_image
  · exact D4_eq_whole_root10_image

def wholeRootPieceHomeomorph (i : Fin 4) :
    ↥(rootContact (pieceRoot i)) ≃ₜ ↥(pieceSet i) :=
  (rootPlaneHomeomorph (pieceRoot i)).trans
    (((wordHomeomorph (word (pieceBlocks i))).image (planeRoot (pieceRoot i))).trans
      (Homeomorph.setCongr (all_four_whole_root_images i).symm))

theorem wholeRootPieceHomeomorph_plane_value (i : Fin 4)
    (x : rootContact (pieceRoot i)) :
    (wholeRootPieceHomeomorph i x : stablePlane) =
      wordHomeomorph (word (pieceBlocks i))
        ⟨(x : R4),R148AffineRootMemberBoundary.rootContact_subset_plane _ x.property⟩ := rfl

theorem wholeRootPieceHomeomorph_r4_value (i : Fin 4)
    (x : rootContact (pieceRoot i)) :
    ((wholeRootPieceHomeomorph i x : stablePlane) : R4) =
      RauzyN4.affineWord (word (pieceBlocks i)) (x : R4) := by
  rw [wholeRootPieceHomeomorph_plane_value,wordHomeomorph_val]

abbrev D1RootHomeomorph : ↥(rootContact 9) ≃ₜ ↥D1 := wholeRootPieceHomeomorph 0
abbrev D2RootHomeomorph : ↥(rootContact 10) ≃ₜ ↥D2 := wholeRootPieceHomeomorph 1
abbrev D3RootHomeomorph : ↥(rootContact 11) ≃ₜ ↥D3 := wholeRootPieceHomeomorph 2
abbrev D4RootHomeomorph : ↥(rootContact 10) ≃ₜ ↥D4 := wholeRootPieceHomeomorph 3

end RauzyN4.R148ActualRecursivePortRootIdentifications

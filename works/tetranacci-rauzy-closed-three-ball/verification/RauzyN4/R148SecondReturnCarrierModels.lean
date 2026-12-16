import RauzyN4.R148MacroReturnContactModels
import RauzyN4.ColouredArcHomeomorphs
import Mathlib.Tactic

/-!
Complete geometric models for the six remaining second-macro return
carriers.  Whole parent recurrences and genuine singleton coding witnesses
identify three affine root carriers, one union of two affine roots with an
entire original arc as interface, and two singleton carriers.

These are statements about complete closed carriers.  They do not assert
open-side retention, an open attachment model, or a fundamental-group map.
-/
noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148SecondReturnCarrierModels

open OriginalStopping AffineCylinderInteriors Coloured.Common
open R148ActualRecursivePortRootIdentifications
open R148ActualRecursivePortDecomposition
open R148ActualFirstMacroFourContacts
open R148FullReturnContactNormalization
open R148MacroReturnContactModels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem branch_zero : branchAffine (0 : Z4) = H := by
  funext x
  simp only [branchAffine, proj_zero, zero_add]

theorem plane_H_image (S : Set R4) (hS : S ⊆ stablePlane) :
    (Subtype.val ⁻¹' (H '' S) : Set stablePlane) =
      planeBranch 0 '' (Subtype.val ⁻¹' S : Set stablePlane) := by
  rw [← branch_zero]
  exact plane_branch_image S hS 0

/-- The actual zero-colour parent with carry 21 is a full root-8 image. -/
theorem parent8_whole_root8 :
    planeParent 8 = planeBranch 0 '' planeRoot 8 := by
  have h : Parents.K 8 = H '' coreSet 3 :=
    Parents.zeroColourPair_as_coreImage 8 3 (by decide)
  have hr : coreSet 3 = rootContact 8 := Noncut.baseCore_eq_root 2
  rw [hr] at h
  rw [planeParent, h, plane_H_image _
    (R148AffineRootMemberBoundary.rootContact_subset_plane 8)]
  rfl

theorem parent15_whole_root11 :
    planeParent 15 = planeBranch 0 '' planeRoot 11 := by
  have h : Parents.K 15 = H '' coreSet 9 := Parents.directCore_image 3
  have hr : coreSet 9 = rootContact 11 := Noncut.baseCore_eq_root 5
  rw [hr] at h
  rw [planeParent, h, plane_H_image _
    (R148AffineRootMemberBoundary.rootContact_subset_plane 11)]
  rfl

theorem parent13_whole_root10 :
    planeParent 13 = planeBranch 0 '' planeRoot 10 := by
  have h := R148AffineRootMemberBoundary.member_full_image 2
  change Parents.K 13 =
    R148AffineRootMemberBoundary.affineWord [0] '' rootContact 10 at h
  change Parents.K 13 = branchAffine 0 '' rootContact 10 at h
  rw [planeParent, h, plane_branch_image _
    (R148AffineRootMemberBoundary.rootContact_subset_plane 10) 0]
  rfl

theorem parent22_whole_root9 : planeParent 22 = planeRoot 9 := by
  have h := R148AffineRootMemberBoundary.member_full_image 4
  change Parents.K 22 =
    R148AffineRootMemberBoundary.affineWord [] '' rootContact 9 at h
  have hr : Parents.K 22 = rootContact 9 := by
    simpa only [R148AffineRootMemberBoundary.affineWord, Set.image_id'] using h
  rw [planeParent, hr]
  rfl

theorem parent9_whole_root11 :
    planeParent 9 = planeBranch 0 '' (planeBranch 0 '' planeRoot 11) := by
  have h := Parents.singleChild_image 9 15 (by decide) (by decide)
  rw [show Parents.label 9 0 = 0 from by decide] at h
  rw [planeParent, h, plane_branch_image _ (Parents.K_plane 15) 0]
  change planeBranch 0 '' planeParent 15 = _
  rw [parent15_whole_root11]

theorem parent21_whole_root10 :
    planeParent 21 = planeBranch intE0 '' (planeBranch 0 '' planeRoot 10) := by
  have h := Parents.singleChild_image 21 13 (by decide) (by decide)
  rw [show Parents.label 21 0 = intE0 from by decide] at h
  rw [planeParent, h, plane_branch_image _ (Parents.K_plane 13) intE0]
  change planeBranch intE0 '' planeParent 13 = _
  rw [parent13_whole_root10]

theorem parent24_whole_root9 :
    planeParent 24 = planeBranch (Coloured.Kernel.carryVector 31) '' planeRoot 9 := by
  have h := Parents.singleChild_image 24 22 (by decide) (by decide)
  rw [show Parents.label 24 0 = Coloured.Kernel.carryVector 31 from by decide] at h
  rw [planeParent, h, plane_branch_image _ (Parents.K_plane 22)
    (Coloured.Kernel.carryVector 31)]
  change planeBranch (Coloured.Kernel.carryVector 31) '' planeParent 22 = _
  rw [parent22_whole_root9]

theorem parent12_whole_root9 :
    planeParent 12 = planeBranch 0 ''
      (planeBranch (Coloured.Kernel.carryVector 31) '' planeRoot 9) := by
  have h := Parents.singleChild_image 12 24 (by decide) (by decide)
  rw [show Parents.label 12 0 = 0 from by decide] at h
  rw [planeParent, h, plane_branch_image _ (Parents.K_plane 24) 0]
  change planeBranch 0 '' planeParent 24 = _
  rw [parent24_whole_root9]

theorem return21_zero_whole_parent8 : returnOverlap 21 0 = planeParent 8 := by
  rw [returnOverlap_four, planePair_empty 1 21 0 (by decide),
    planePair_empty 2 21 0 (by decide), planePair_empty 3 21 0 (by decide),
    union_empty, union_empty, union_empty]
  exact (planeParent_pair 8 0 21 0 (by decide)).symm

theorem return21_one_whole_two_parents :
    returnOverlap 21 1 = planeParent 9 ∪ planeParent 21 := by
  rw [returnOverlap_four, planePair_empty 2 21 1 (by decide),
    planePair_empty 3 21 1 (by decide), union_empty, union_empty,
    ← planeParent_pair 9 0 21 1 (by decide),
    ← planeParent_pair 21 1 21 1 (by decide)]

theorem bank127_eq27 : kernelPoint 127 = kernelPoint 27 := by
  apply Subtype.ext
  exact congrArg Coloured.Kernel.rationalPoint (by decide)

/-- The finite exit has a separately proved actual colour-zero address. -/
theorem bank127_in_pair_zero24one : kernelPoint 127 ∈ planePair 0 24 1 := by
  refine ⟨?_, Coloured.Kernel.witnessPoint_right 127⟩
  change (kernelPoint 127 : R4) ∈ Coloured.tile 0
  rw [bank127_eq27]
  exact Coloured.Kernel.witnessPoint_left 27

theorem return24_one_whole_parent12 : returnOverlap 24 1 = planeParent 12 := by
  rw [returnOverlap_four, planePair_empty 1 24 1 (by decide),
    planePair_singleton 2 24 1 28 (by decide),
    planePair_empty 3 24 1 (by decide)]
  change ((planePair 0 24 1 ∪ ∅) ∪ {kernelPoint 127}) ∪ ∅ = _
  rw [union_empty, union_empty,
    union_eq_left.mpr (singleton_subset_iff.mpr bank127_in_pair_zero24one)]
  exact (planeParent_pair 12 0 24 1 (by decide)).symm

theorem return31_zero_whole_parent24 : returnOverlap 31 0 = planeParent 24 := by
  rw [returnOverlap_four, planePair_empty 0 31 0 (by decide),
    planePair_empty 2 31 0 (by decide), planePair_empty 3 31 0 (by decide),
    empty_union, union_empty, union_empty]
  exact (planeParent_pair 24 1 31 0 (by decide)).symm

theorem return24_zero_whole_singleton :
    returnOverlap 24 0 = {kernelPoint 47} := by
  rw [returnOverlap_zero]
  exact first_mixed24_singleton

theorem return36_zero_whole_singleton :
    returnOverlap 36 0 = {kernelPoint 137} := by
  rw [returnOverlap_four, planePair_empty 0 36 0 (by decide),
    planePair_empty 1 36 0 (by decide), planePair_singleton 2 36 0 31 (by decide),
    planePair_empty 3 36 0 (by decide), empty_union, empty_union, union_empty]
  rfl

theorem return21_zero_whole_root8 :
    returnOverlap 21 0 = planeBranch 0 '' planeRoot 8 := by
  rw [return21_zero_whole_parent8, parent8_whole_root8]

theorem return21_one_whole_two_roots :
    returnOverlap 21 1 =
      (planeBranch 0 '' (planeBranch 0 '' planeRoot 11)) ∪
      (planeBranch intE0 '' (planeBranch 0 '' planeRoot 10)) := by
  rw [return21_one_whole_two_parents, parent9_whole_root11, parent21_whole_root10]

theorem return24_one_whole_root9 :
    returnOverlap 24 1 = planeBranch 0 ''
      (planeBranch (Coloured.Kernel.carryVector 31) '' planeRoot 9) := by
  rw [return24_one_whole_parent12, parent12_whole_root9]

theorem return31_zero_whole_root9 :
    returnOverlap 31 0 = planeBranch (Coloured.Kernel.carryVector 31) '' planeRoot 9 := by
  rw [return31_zero_whole_parent24, parent24_whole_root9]

/-- The WHOLE interface of the two root images, not merely a selected tie. -/
theorem parent9_inter_parent21_eq_originalArc4 :
    planeParent 9 ∩ planeParent 21 =
      (Subtype.val ⁻¹' ArcGeometry.originalArc 4 : Set stablePlane) := by
  rw [planeParent_pair 9 0 21 1 (by decide),
    planeParent_pair 21 1 21 1 (by decide)]
  ext x
  change (((x : R4) ∈ Coloured.tile 0 ∧
      (x : R4) - proj (Coloured.Kernel.carryVector 21) ∈ Coloured.tile 1) ∧
    ((x : R4) ∈ Coloured.tile 1 ∧
      (x : R4) - proj (Coloured.Kernel.carryVector 21) ∈ Coloured.tile 1)) ↔
    (x : R4) ∈ realize (Data.config (ArcData.arcId 4))
  rw [show Data.config (ArcData.arcId 4) =
    [(0,0),(1,0),(1,Coloured.Kernel.carryVector 21)] from by decide]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨x.property, ?_⟩
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · simpa only [proj_zero, sub_zero] using h0.1
    · simpa only [proj_zero, sub_zero] using h1.1
    · exact h0.2
  · intro hx
    have h0 := hx.2 (0,0) (by simp)
    have h1 := hx.2 (1,0) (by simp)
    have hr := hx.2 (1,Coloured.Kernel.carryVector 21) (by simp)
    exact ⟨⟨by simpa only [proj_zero, sub_zero] using h0, hr⟩,
      ⟨by simpa only [proj_zero, sub_zero] using h1, hr⟩⟩

def originalArcPlaneHomeomorph (a : ArcData.ArcId) :
    ↥(ArcGeometry.originalArc a) ≃ₜ
      ↥(Subtype.val ⁻¹' ArcGeometry.originalArc a : Set stablePlane) where
  toFun x := ⟨⟨(x : R4), contact_plane (ArcData.arcId a) x.property⟩, x.property⟩
  invFun x := ⟨((x : stablePlane) : R4), x.property⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- An actual interval model onto the complete common arc of the two roots. -/
def return21_one_interface_homeomorph :
    ReversingZipper.Interval ≃ₜ ↥(planeParent 9 ∩ planeParent 21) :=
  (ArcGeometry.originalArcHomeomorph 4).trans
    ((originalArcPlaneHomeomorph 4).trans
      (Homeomorph.setCongr parent9_inter_parent21_eq_originalArc4.symm))

def return21OneJoinPoint : stablePlane :=
  ⟨contactPoint 61, Coloured.Kernel.rationalPoint_plane (Data.pointNum 61)⟩

theorem return21_one_join_point_eq_kernel90 :
    return21OneJoinPoint = kernelPoint 90 := by
  apply Subtype.ext
  exact congrArg Coloured.Kernel.rationalPoint (by decide)

theorem return21_one_join_point_whole_memberships :
    return21OneJoinPoint ∈ planeParent 9 ∩ planeParent 21 := by
  rw [parent9_inter_parent21_eq_originalArc4]
  change contactPoint 61 ∈ contact 61
  exact contactPoint_mem 61 (by decide)

theorem return21_one_two_roots_actual_join :
    ((planeBranch 0 '' (planeBranch 0 '' planeRoot 11)) ∩
      (planeBranch intE0 '' (planeBranch 0 '' planeRoot 10))).Nonempty := by
  rw [← parent9_whole_root11, ← parent21_whole_root10]
  exact ⟨return21OneJoinPoint, return21_one_join_point_whole_memberships⟩

theorem planeParent_isPathConnected (p : OccurrenceData.ParentId) :
    IsPathConnected (planeParent p) :=
  (Parents.original_parents_pathConnected p).preimage_coe (Parents.K_plane p)

theorem return21_zero_isPathConnected : IsPathConnected (returnOverlap 21 0) := by
  rw [return21_zero_whole_parent8]
  exact planeParent_isPathConnected 8

theorem return21_one_isPathConnected : IsPathConnected (returnOverlap 21 1) := by
  rw [return21_one_whole_two_parents]
  exact (planeParent_isPathConnected 9).union (planeParent_isPathConnected 21)
    ⟨return21OneJoinPoint, return21_one_join_point_whole_memberships⟩

theorem return24_zero_isPathConnected : IsPathConnected (returnOverlap 24 0) := by
  rw [return24_zero_whole_singleton]
  exact isPathConnected_singleton _

theorem return24_one_isPathConnected : IsPathConnected (returnOverlap 24 1) := by
  rw [return24_one_whole_parent12]
  exact planeParent_isPathConnected 12

theorem return31_zero_isPathConnected : IsPathConnected (returnOverlap 31 0) := by
  rw [return31_zero_whole_parent24]
  exact planeParent_isPathConnected 24

theorem return36_zero_isPathConnected : IsPathConnected (returnOverlap 36 0) := by
  rw [return36_zero_whole_singleton]
  exact isPathConnected_singleton _

def secondReturnCarry : Fin 6 → Fin 37 := ![21,21,24,24,31,36]
def secondReturnColour : Fin 6 → Coloured.Colour := ![0,1,0,1,0,0]
def secondReturnCarrier (i : Fin 6) : Set stablePlane :=
  returnOverlap (secondReturnCarry i) (secondReturnColour i)

def secondReturnWholeModel : Fin 6 → Set stablePlane :=
  ![planeBranch 0 '' planeRoot 8,
    (planeBranch 0 '' (planeBranch 0 '' planeRoot 11)) ∪
      (planeBranch intE0 '' (planeBranch 0 '' planeRoot 10)),
    {kernelPoint 47},
    planeBranch 0 '' (planeBranch (Coloured.Kernel.carryVector 31) '' planeRoot 9),
    planeBranch (Coloured.Kernel.carryVector 31) '' planeRoot 9,
    {kernelPoint 137}]

theorem second_return_carrier_whole_model (i : Fin 6) :
    secondReturnCarrier i = secondReturnWholeModel i := by
  fin_cases i
  · exact return21_zero_whole_root8
  · exact return21_one_whole_two_roots
  · exact return24_zero_whole_singleton
  · exact return24_one_whole_root9
  · exact return31_zero_whole_root9
  · exact return36_zero_whole_singleton

theorem second_return_carrier_isPathConnected (i : Fin 6) :
    IsPathConnected (secondReturnCarrier i) := by
  fin_cases i
  · exact return21_zero_isPathConnected
  · exact return21_one_isPathConnected
  · exact return24_zero_isPathConnected
  · exact return24_one_isPathConnected
  · exact return31_zero_isPathConnected
  · exact return36_zero_isPathConnected

/-- Every pair of actual complete carrier points is joined inside it. -/
theorem second_return_carrier_all_points_joined (i : Fin 6)
    (x y : stablePlane) (hx : x ∈ secondReturnCarrier i)
    (hy : y ∈ secondReturnCarrier i) :
    JoinedIn (secondReturnCarrier i) x y :=
  (second_return_carrier_isPathConnected i).joinedIn x hx y hy

end RauzyN4.R148SecondReturnCarrierModels

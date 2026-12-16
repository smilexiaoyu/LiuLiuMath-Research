import RauzyN4.R148FullReturnContactNormalization

/-! Exact remaining mixed-contact models. Whole coloured parents are bound
to their original disk images. Singleton exits are absorbed only after
checking their actual two-sided memberships; a rank table alone is not used
as an identity of carriers. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148MacroReturnContactModels
open OriginalStopping AffineCylinderInteriors Coloured.Common
open R148ActualRecursivePortRootIdentifications R148ActualRecursivePortDecomposition
open R148FullReturnContactNormalization R148ActualFirstMacroFourContacts
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem planePair_empty (i : Coloured.Colour) (c : Fin 37) (j : Coloured.Colour)
    (hr : 0 < Coloured.Kernel.rank (i,c,j)) : planePair i c j = ∅ := by
  unfold planePair
  rw [Coloured.Kernel.pair_empty_of_rank_pos _ hr]
  exact preimage_empty

theorem planePair_singleton (i : Coloured.Colour) (c : Fin 37) (j : Coloured.Colour)
    (k : Fin 38) (hk : Coloured.Kernel.singletonId k = (i,c,j)) :
    planePair i c j = {kernelPoint (Coloured.Kernel.singletonWitness k)} := by
  have h := Coloured.Kernel.pair_singleton k
  rw [hk] at h
  ext x
  change (x : R4) ∈ Coloured.pairSet (Coloured.Kernel.state (i,c,j)) ↔ _
  rw [h]
  exact ⟨fun hx => mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hx)),
    fun hx => mem_singleton_iff.mpr (congrArg Subtype.val (mem_singleton_iff.mp hx))⟩

theorem planeParent_pair (p : OccurrenceData.ParentId)
    (i : Coloured.Colour) (c : Fin 37) (j : Coloured.Colour)
    (hc : Data.config (OccurrenceData.parentId p) = [(i,0),(j,Coloured.Kernel.carryVector c)]) :
    planeParent p = planePair i c j := by
  ext x
  change (x : R4) ∈ realize (Data.config (OccurrenceData.parentId p)) ↔
    ((x : R4) ∈ Coloured.tile i ∧
      (x : R4)-proj (Coloured.Kernel.carryVector c) ∈ Coloured.tile j)
  rw [hc]
  constructor
  · intro hx
    refine ⟨?_,hx.2 (j,Coloured.Kernel.carryVector c) (by simp)⟩
    simpa only [proj_zero,sub_zero] using hx.2 (i,0) (by simp)
  · intro hx
    refine ⟨x.property,?_⟩
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · simpa only [proj_zero,sub_zero] using hx.1
    · exact hx.2

theorem returnOverlap_four (c : Fin 37) (j : Coloured.Colour) :
    returnOverlap c j = ((planePair 0 c j ∪ planePair 1 c j) ∪ planePair 2 c j) ∪ planePair 3 c j := by
  rw [returnOverlap_whole_colours]
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl hi))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro (((hx|hx)|hx)|hx)
    · exact mem_iUnion.mpr ⟨0,hx⟩
    · exact mem_iUnion.mpr ⟨1,hx⟩
    · exact mem_iUnion.mpr ⟨2,hx⟩
    · exact mem_iUnion.mpr ⟨3,hx⟩

theorem bank85_eq38 : kernelPoint 85 = kernelPoint 38 := by
  apply Subtype.ext
  exact congrArg Coloured.Kernel.rationalPoint (by decide)

theorem bank152_eq186 : kernelPoint 152 = kernelPoint 186 := by
  apply Subtype.ext
  exact congrArg Coloured.Kernel.rationalPoint (by decide)

theorem bank38_in_pair_zero20zero : kernelPoint 38 ∈ planePair 0 20 0 := by
  refine ⟨Coloured.Kernel.witnessPoint_left 38,?_⟩
  have h := Coloured.Kernel.witnessPoint_right 85
  change (kernelPoint 85 : R4)-proj (Coloured.Kernel.carryVector 20) ∈ Coloured.tile 0 at h
  rw [bank85_eq38] at h
  exact h

theorem bank152_in_pair_zero20zero : kernelPoint 152 ∈ planePair 0 20 0 := by
  rw [bank152_eq186]
  exact Coloured.Kernel.witnessPoint_mem 186

theorem bank38_in_pair_one20one : kernelPoint 38 ∈ planePair 1 20 1 := by
  refine ⟨?_,Coloured.Kernel.witnessPoint_right 38⟩
  have h := Coloured.Kernel.witnessPoint_left 85
  change (kernelPoint 85 : R4) ∈ Coloured.tile 1 at h
  rw [bank85_eq38] at h
  exact h

theorem mixed20_whole_parent6 : returnOverlap 20 0 = planeParent 6 := by
  rw [returnOverlap_four,planePair_singleton 1 20 0 18 (by decide),
    planePair_empty 2 20 0 (by decide),planePair_singleton 3 20 0 35 (by decide)]
  change ((planePair 0 20 0 ∪ {kernelPoint 85}) ∪ ∅) ∪ {kernelPoint 152} = _
  rw [bank85_eq38,union_empty,
    union_eq_left.mpr (singleton_subset_iff.mpr bank38_in_pair_zero20zero),
    union_eq_left.mpr (singleton_subset_iff.mpr bank152_in_pair_zero20zero)]
  exact (planeParent_pair 6 0 20 0 (by decide)).symm

theorem mixed20_colour1_whole_parent19 : returnOverlap 20 1 = planeParent 19 := by
  rw [returnOverlap_four,planePair_singleton 0 20 1 8 (by decide),
    planePair_empty 2 20 1 (by decide),planePair_empty 3 20 1 (by decide)]
  change (({kernelPoint 38} ∪ planePair 1 20 1) ∪ ∅) ∪ ∅ = _
  rw [union_empty,union_empty,union_eq_right.mpr (singleton_subset_iff.mpr bank38_in_pair_one20one)]
  exact (planeParent_pair 19 1 20 1 (by decide)).symm

theorem mixed23_colour1_whole_two_parents :
    returnOverlap 23 1 = planeParent 11 ∪ planeParent 30 := by
  rw [returnOverlap_four,planePair_empty 1 23 1 (by decide),
    planePair_empty 3 23 1 (by decide),union_empty,union_empty,
    ←planeParent_pair 11 0 23 1 (by decide),←planeParent_pair 30 2 23 1 (by decide)]

theorem mixed9_zero_empty : returnOverlap 9 0 = ∅ := returnOverlap_empty 9 0 (by decide)

theorem mixed9_one_singleton : returnOverlap 9 1 = {kernelPoint 18} := by
  rw [returnOverlap_four,planePair_singleton 0 9 1 3 (by decide),
    planePair_empty 1 9 1 (by decide),planePair_empty 2 9 1 (by decide),
    planePair_empty 3 9 1 (by decide),union_empty,union_empty,union_empty]
  rfl

theorem mixed30_zero_singleton : returnOverlap 30 0 = {kernelPoint 94} := by
  rw [returnOverlap_zero]
  exact mixed_singleton 30 1 21 (by decide) (by decide)

theorem plane_branch_image (S : Set R4) (hS : S ⊆ stablePlane) (q : Z4) :
    (Subtype.val ⁻¹' (branchAffine q '' S) : Set stablePlane) =
      planeBranch q '' (Subtype.val ⁻¹' S : Set stablePlane) := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨⟨y,hS hy⟩,hy,Subtype.ext he⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨(y : R4),hy,congrArg Subtype.val he⟩

theorem parent6_whole_root7 : planeParent 6 = planeBranch 0 '' planeRoot 7 := by
  have h := R148AffineRootMemberBoundary.member_full_image 0
  change Parents.K 6 = R148AffineRootMemberBoundary.affineWord [0] '' rootContact 7 at h
  have he : R148AffineRootMemberBoundary.affineWord [0] = branchAffine 0 := rfl
  rw [he] at h
  rw [planeParent,h]
  exact plane_branch_image _ (R148AffineRootMemberBoundary.rootContact_subset_plane 7) 0

theorem parent19_whole_root9 : planeParent 19 =
    planeBranch intE0 '' (planeBranch 0 '' planeRoot 9) := by
  have h := Parents.singleChild_image 19 10 (by decide) (by decide)
  change Parents.K 19 = branchAffine intE0 '' Parents.K 10 at h
  rw [planeParent,h,plane_branch_image _ (Parents.K_plane 10)]
  change planeBranch intE0 '' planeParent 10 = _
  rw [←mixedOverlap23_eq_parent10,mixedOverlap23_eq_plane_root_image]
  rfl

theorem parent30_whole_root9 : planeParent 30 = planeBranch intE0 '' planeRoot 9 := by
  have h := R148AffineRootMemberBoundary.member_full_image 7
  change Parents.K 30 = R148AffineRootMemberBoundary.affineWord [intE0] '' rootContact 9 at h
  change Parents.K 30 = branchAffine intE0 '' rootContact 9 at h
  rw [planeParent,h]
  exact plane_branch_image _ (R148AffineRootMemberBoundary.rootContact_subset_plane 9) _

theorem parent11_whole_root10 : planeParent 11 =
    planeBranch 0 '' (planeBranch (Coloured.Kernel.carryVector 29) '' planeRoot 10) := by
  have h := Parents.singleChild_image 11 23 (by decide) (by decide)
  rw [show Parents.label 11 0 = 0 from by decide] at h
  change Parents.K 11 = branchAffine 0 '' Parents.K 23 at h
  rw [planeParent,h,plane_branch_image _ (Parents.K_plane 23)]
  change planeBranch 0 '' planeParent 23 = _
  rw [←mixedOverlap29_eq_parent23,mixedOverlap29_eq_plane_root_image]
  rfl

end RauzyN4.R148MacroReturnContactModels

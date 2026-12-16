import RauzyN4.R148ActualFirstMacroOpenAttachment

/-! The four WHOLE contacts between the first two new stopping cells and
old2/old3 in the literal first macro. All infinite tails are retained.
The off-diagonal pair has exactly the SAME discarded tie as DX.
No all-eight-predecessor or local-core-zero assertion is made. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualFirstMacroFourContacts
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortRootIdentifications
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroTripleWitness
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroOpenAttachment
open R148ActualRecursiveOpenDiskPorts R148ActualRecursivePortDecomposition
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

def firstMacroOld3 : OriginalStopping.Blocks := firstCutCell 3

/-- An entire equal-scale pair, in the literal old-word ambient frame. -/
theorem equal_scale_pair_image (base other : OriginalStopping.Blocks) (r : Fin 12)
    (hl : (word other).length = (word base).length)
    (hs : wordShift (word other) = wordShift (word base) +
      (integerM^[(word base).length]) (rootAt r)) :
    wordHomeomorph (word base) '' (planeTranslate 0 ∪ planeTranslate (rootAt r)) =
      planeCell base ∪ planeCell other := by
  have h0 : wordHomeomorph (word base) '' planeTranslate 0 = planeCell base :=
    (planeCell_eq_homeomorph_image base).symm
  have h1 : wordHomeomorph (word base) '' planeTranslate (rootAt r) = planeCell other := by
    rw [←planeLatticeShift_tile (rootAt_a3 r),image_image,
      planeCell_eq_homeomorph_image other]
    exact Set.image_congr (fun z _ =>
      (wordHomeomorph_comp_planeLatticeShift _ _ _ hl hs z).symm)
  rw [image_union,h0,h1]

theorem equal_scale_pair_root (base other : OriginalStopping.Blocks) (r : Fin 12)
    (hl : (word other).length = (word base).length)
    (hs : wordShift (word other) = wordShift (word base) +
      (integerM^[(word base).length]) (rootAt r)) :
    planeCell other ∩ planeCell base = wordHomeomorph (word base) '' planeRoot r := by
  have h0 : wordHomeomorph (word base) '' planeTranslate 0 = planeCell base :=
    (planeCell_eq_homeomorph_image base).symm
  have h1 : wordHomeomorph (word base) '' planeTranslate (rootAt r) = planeCell other := by
    rw [←planeLatticeShift_tile (rootAt_a3 r),image_image,
      planeCell_eq_homeomorph_image other]
    exact Set.image_congr (fun z _ =>
      (wordHomeomorph_comp_planeLatticeShift _ _ _ hl hs z).symm)
  have hr : planeRoot r = planeTranslate 0 ∩ planeTranslate (rootAt r) := by
    ext x
    change (x : R4) ∈ originalTile ∩ translatedTile (rootAt r) ↔
      (x : R4) ∈ translatedTile 0 ∩ translatedTile (rootAt r)
    rw [translatedTile_zero]
  rw [hr,Set.image_inter (wordHomeomorph (word base)).injective,h0,h1,inter_comm]

/-- Exhaustive four-colour singleton reduction, using whole kernel sets. -/
theorem mixed_singleton (c : Fin 37) (i : Coloured.Colour) (k : Fin 38)
    (hk : Coloured.Kernel.singletonId k = (i,c,0))
    (hr : ∀ j : Coloured.Colour, j ≠ i → 0 < Coloured.Kernel.rank (j,c,0)) :
    mixedOverlap c = {kernelPoint (Coloured.Kernel.singletonWitness k)} := by
  have hp : planePair i c 0 = {kernelPoint (Coloured.Kernel.singletonWitness k)} := by
    have h := Coloured.Kernel.pair_singleton k
    rw [hk] at h
    ext x
    change (x : R4) ∈ Coloured.pairSet (Coloured.Kernel.state (i,c,0)) ↔ _
    rw [h]
    constructor
    · intro hx
      exact mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hx))
    · intro hx
      exact mem_singleton_iff.mpr (congrArg Subtype.val (mem_singleton_iff.mp hx))
  rw [mixedOverlap_whole_coloured_cover]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    by_cases he : j = i
    · subst j
      exact hp ▸ hj
    · change (x : R4) ∈ Coloured.pairSet (Coloured.Kernel.state (j,c,0)) at hj
      rw [Coloured.Kernel.pair_empty_of_rank_pos _ (hr j he)] at hj
      exact hj.elim
  · intro x hx
    exact mem_iUnion.mpr ⟨i,hp.symm ▸ hx⟩

theorem first_mixed24_singleton : mixedOverlap 24 = {kernelPoint 47} := by
  have hr : ∀ j : Coloured.Colour, j ≠ 0 → 0 < Coloured.Kernel.rank (j,24,0) := by decide
  simpa only [show Coloured.Kernel.singletonWitness 10 = 47 from by decide] using
    mixed_singleton 24 0 10 (by decide) hr

theorem first_new0_old3_whole_singleton :
    planeCell firstMacroNew0 ∩ planeCell firstMacroOld3 = {firstTiePoint} := by
  rw [normalized_whole_intersection firstMacroNew0 firstMacroOld3 24 (by decide) (by decide),
    first_mixed24_singleton,Set.image_singleton,first_tie_point_eq_new0_bank]
  have h47 : kernelPoint 47 = kernelPoint 15 := by
    apply Subtype.ext
    exact congrArg Coloured.Kernel.rationalPoint (by decide)
  rw [h47]

theorem first_new1_old3_whole_root2 :
    planeCell firstMacroNew1 ∩ planeCell firstMacroOld3 =
      wordHomeomorph (word firstMacroOld3) '' planeRoot 2 :=
  equal_scale_pair_root firstMacroOld3 firstMacroNew1 2 (by decide) (by decide)

def secondMacroRootHomeomorph :
    ↥(rootContact 2) ≃ₜ ↥(planeCell firstMacroNew1 ∩ planeCell firstMacroOld3) :=
  (rootPlaneHomeomorph 2).trans
    (((wordHomeomorph (word firstMacroOld3)).image (planeRoot 2)).trans
      (Homeomorph.setCongr first_new1_old3_whole_root2.symm))

theorem secondMacroRootHomeomorph_value (x : rootContact 2) :
    (secondMacroRootHomeomorph x : stablePlane) =
      wordHomeomorph (word firstMacroOld3) (rootPointPlane 2 x) := rfl

theorem first_tie_mem_old3 : firstTiePoint ∈ planeCell firstMacroOld3 :=
  (first_new0_old3_whole_singleton.symm.subset (mem_singleton firstTiePoint)).2

theorem four_cell_intersection_singleton :
    (planeCell firstMacroNew0 ∩ planeCell firstMacroOld2) ∩
      (planeCell firstMacroNew1 ∩ planeCell firstMacroOld3) = {firstTiePoint} := by
  apply Subset.antisymm
  · rintro x ⟨⟨h0,h2⟩,h1,h3⟩
    exact first_tie_triple_whole_singleton.subset ⟨h0,h1,h2⟩
  · intro x hx
    obtain rfl := mem_singleton_iff.mp hx
    exact ⟨⟨first_tie_point_whole_memberships.1,first_tie_point_whole_memberships.2.2⟩,
      first_tie_point_whole_memberships.2.1,first_tie_mem_old3⟩

/-- Both off-diagonal FULL contacts disappear in the same literal U0. -/
theorem first_off_diagonal_open_contacts_empty :
    (planeCell firstMacroNew0 ∩ planeCell firstMacroOld3) ∩ firstMacroU0 = ∅ ∧
    (planeCell firstMacroNew1 ∩ planeCell firstMacroOld2) ∩ firstMacroU0 = ∅ := by
  refine ⟨?_,first_tie_second_cross_piece_open_cut_eq_empty⟩
  rw [first_new0_old3_whole_singleton]
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,hU⟩
  obtain rfl := mem_singleton_iff.mp hx
  exact first_tie_point_not_mem_first_macro_U0 hU

end RauzyN4.R148ActualFirstMacroFourContacts

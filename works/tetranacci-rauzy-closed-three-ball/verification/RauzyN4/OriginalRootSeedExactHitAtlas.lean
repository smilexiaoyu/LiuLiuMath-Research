import RauzyN4.OriginalRootSeedRelationEquivalences
import RauzyN4.OriginalAllScaleProperExactStrata

/-! Complete 74-entry exact-hit seed atlas and its exact deleted-point finite
relation. Counts are indexed root/mask occurrences, not globally distinct
ambient points. No local H2, root-disk or ball conclusion is asserted. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.SeedHit
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.Cofaces.ExactStrata.Seed
set_option autoImplicit false
set_option maxHeartbeats 20000000

def seedHitCatalogue (r : Fin 12) : Finset (Finset Cell) :=
  (exactMasks r).toFinset.image (maskCells r)

theorem actual_seed_catalogue_complete (r : Fin 12) (S : Finset Cell) :
    (∃ y : rootContact r, seedHitCells r y = S) ↔ S ∈ seedHitCatalogue r := by
  change S ∈ {S | ∃ y : rootContact r, seedHitCells r y = S} ↔ _
  rw [seed_complete_hit_sets]
  simp only [seedHitCatalogue,Finset.mem_image,List.mem_toFinset,mem_setOf_eq,maskCells]

def seedCatalogueCount : Fin 12 → ℕ := ![6,3,1,9,5,13,13,5,9,1,3,6]

theorem seed_catalogue_card : ∀ r : Fin 12,
    (seedHitCatalogue r).card = seedCatalogueCount r := by decide +kernel

theorem seed_catalogue_total : (List.finRange 12).foldl
    (fun n r => n + (seedHitCatalogue r).card) 0 = 74 := by decide +kernel

theorem positive_masks_nodup : ∀ r : Fin 12, (positiveSeedMasks r).Nodup := by decide +kernel

theorem exact_masks_nodup : ∀ r : Fin 12, (exactMasks r).Nodup := by decide +kernel

theorem seed_positive_total : (List.finRange 12).foldl
    (fun n r => n + (positiveSeedMasks r).length) 0 = 92 := by decide +kernel

theorem rejected_mask_flags : ∀ (r : Fin 12) (m : Fin 32),
    m.val ∈ rejectedProperMasks r →
      m.val < 2^(rootCover r).members.length ∧
      m.val ∈ positiveSeedMasks r ∧ m.val ∉ exactMasks r := by decide +kernel

theorem positive_but_not_exact_regression (r : Fin 12) (m : Fin 32)
    (hm : m.val ∈ rejectedProperMasks r) :
    (joint (select (rootCover r).members m.val)).Nonempty ∧
      ¬ (seedStratum r m.val).Nonempty := by
  have h := rejected_mask_flags r m hm
  refine ⟨?_,?_⟩
  · obtain ⟨g,hg,he⟩ := List.mem_map.mp h.2.1
    rw [← he]
    exact (rootClassifier r).positive_nonempty g hg
  · intro hx
    exact h.2.2 ((seed_exact_hit_classification r ⟨m.val,h.1⟩).mp hx)

/-- Original all-tail stratum data and both exact relation-coordinate maps
are concrete input for subsequent finite H1 calculations, not their result. -/
theorem exact_deleted_relation_available (r : Fin 12) (x : rootContact r)
    (p : ℕ) (hp : seedHitCells r x = maskCells r p) :
    ∃ e : RealizedHitLabel r x 0 ≃ SurvivingSeedMask r p,
    ∃ f : AvoidingLabel r x 0 ≃ AvoidingSeedMask r p,
      ∀ C B, HitBelow C B ↔ seedIncidence r (e C).val.val (f B).val.val = true :=
  ⟨seedHitEquiv r x p hp,seedAvoidingEquiv r x p hp,
    seed_relation_equivalences_preserve_incidence r x p hp⟩

/-- Every actual deleted point has one of the 74 certified root/mask models;
there is no unproved classification parameter in this final existence term. -/
theorem every_deleted_point_seed_model (r : Fin 12) (x : rootContact r) :
    ∃ p ∈ exactMasks r,
    ∃ e : RealizedHitLabel r x 0 ≃ SurvivingSeedMask r p,
    ∃ f : AvoidingLabel r x 0 ≃ AvoidingSeedMask r p,
      ∀ C B, HitBelow C B ↔ seedIncidence r (e C).val.val (f B).val.val = true := by
  have h : seedHitCells r x ∈
      {S | ∃ m ∈ exactMasks r, (select (rootCover r).members m).toFinset = S} := by
    rw [← seed_complete_hit_sets]
    exact ⟨x,rfl⟩
  obtain ⟨p,hp,hcode⟩ := h
  exact ⟨p,hp,exact_deleted_relation_available r x p hcode.symm⟩

end RauzyN4.PunctureGeometry.SeedHit

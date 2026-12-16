import RauzyN4.OriginalRootSeedCyclicHomology

/-! Exact integer H1 of all 74 certified seed deletion regimes, attached to
actual original root points and to the unchanged two relation-chain quotients.
No seed-to-colimit injectivity or point-type stabilization is asserted. -/
noncomputable section
open Set
namespace RauzyN4.PunctureGeometry.SeedHit
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.Cofaces.Faces.Finite
open Coloured.Common.Cofaces.ExactStrata Coloured.Common.Cofaces.ExactStrata.Seed
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem seed_point_mask_exists (r : Fin 12) (x : rootContact r) :
    ∃ p ∈ exactMasks r, seedHitCells r x = maskCells r p := by
  have h : seedHitCells r x ∈
      {S | ∃ m ∈ exactMasks r, (select (rootCover r).members m).toFinset = S} := by
    rw [← seed_complete_hit_sets]
    exact ⟨x,rfl⟩
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp,he.symm⟩

/-- The numeric case identification is not an unproved external parameter:
it is obtained for every original deleted point. -/
theorem original_seed_H1_complete_profile (r : Fin 12) (x : rootContact r) :
    ∃ p ∈ exactMasks r, seedHitCells r x = maskCells r p ∧
      (¬ seedCyclicRegime r p → Subsingleton (hitSimplicialH1 r x 0)) ∧
      (seedCyclicRegime r p → Nonempty (hitSimplicialH1 r x 0 ≃ₗ[ℤ] ℤ)) := by
  obtain ⟨p,hex,hp⟩ := seed_point_mask_exists r x
  refine ⟨p,hex,hp,?_,?_⟩
  · intro hnon
    exact original_seed_H1_zero_of_noncyclic r x p hp hex hnon
  · rintro ⟨hr,rfl⟩
    exact ⟨CyclicSeed.original_seed_H1_equiv_int r hr x hp⟩

theorem original_seed_H1_zero_or_integer (r : Fin 12) (x : rootContact r) :
    Subsingleton (hitSimplicialH1 r x 0) ∨
      Nonempty (hitSimplicialH1 r x 0 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨p,_,_,hzero,hint⟩ := original_seed_H1_complete_profile r x
  by_cases h : seedCyclicRegime r p
  · exact Or.inr (hint h)
  · exact Or.inl (hzero h)

/-- Original avoiding-side chain homology has the same certified values. -/
theorem original_avoiding_seed_H1_zero_or_integer (r : Fin 12) (x : rootContact r) :
    Subsingleton (avoidingSimplicialH1 r x 0) ∨
      Nonempty (avoidingSimplicialH1 r x 0 ≃ₗ[ℤ] ℤ) := by
  rcases original_seed_H1_zero_or_integer r x with hz | he
  · letI := hz
    exact Or.inl ⟨fun a b => (originalAvoidingHitH1Equiv r x 0).injective
      (Subsingleton.elim _ _)⟩
  · exact Or.inr (he.map (fun e => (originalAvoidingHitH1Equiv r x 0).trans e))

def seedNoncyclicCounts : Fin 12 → ℕ := ![6,3,1,9,5,12,12,5,9,1,3,6]
def seedCyclicCounts : Fin 12 → ℕ := ![0,0,0,0,0,1,1,0,0,0,0,0]

theorem seed_regime_count_table : ∀ r : Fin 12,
    ((exactMasks r).filter (fun p => decide (¬ seedCyclicRegime r p))).length =
      seedNoncyclicCounts r ∧
    ((exactMasks r).filter (fun p => decide (seedCyclicRegime r p))).length =
      seedCyclicCounts r := by decide +kernel

theorem seed_regime_totals :
    (List.finRange 12).foldl (fun z r => z + seedNoncyclicCounts r) 0 = 72 ∧
    (List.finRange 12).foldl (fun z r => z + seedCyclicCounts r) 0 = 2 := by decide +kernel

/-- Both exceptional seed regimes have actual original-point witnesses. -/
theorem cyclic_seed_regimes_realized (r : Fin 12) (hr : r = 5 ∨ r = 6) :
    ∃ x : rootContact r, seedHitCells r x = maskCells r 2 ∧
      Nonempty (hitSimplicialH1 r x 0 ≃ₗ[ℤ] ℤ) := by
  have hex : 2 ∈ exactMasks r := by rcases hr with rfl | rfl <;> decide +kernel
  have he : maskCells r 2 ∈ seedHitCatalogue r := by
    exact Finset.mem_image.mpr ⟨2,List.mem_toFinset.mpr hex,rfl⟩
  obtain ⟨x,hx⟩ := (actual_seed_catalogue_complete r _).mpr he
  exact ⟨x,hx,⟨CyclicSeed.original_seed_H1_equiv_int r hr x hx⟩⟩

end RauzyN4.PunctureGeometry.SeedHit

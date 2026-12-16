import RauzyN4.BoundaryDualityCertified

/-! Canonical restriction is defined on the SAME ambient open-neighborhood
representatives, independently of complementEquiv. -/
noncomputable section
open Set Topology TopologicalSpace Classical CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.IntegralComplementRestriction
open R148IntegerNeighborhoodCohomology R148SphereNeighborhoodCompactCohomology
open R148PunctureNeighborhoodCohomology (AmbientNeighborhood)
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {K L M : Set SphereThree}

def reindex (hKL : K ⊆ L) (U : AmbientNeighborhood (subsetEmbedding L)) :
    AmbientNeighborhood (subsetEmbedding K) where
  carrier := U.carrier
  isOpen := U.isOpen
  contains := by
    rintro _ ⟨x,rfl⟩
    exact U.contains ⟨⟨x.val,hKL x.property⟩,rfl⟩

theorem reindex_mono (hKL : K ⊆ L) (U V : AmbientNeighborhood (subsetEmbedding L))
    (hUV : U ≤ V) : reindex hKL U ≤ reindex hKL V := hUV

def restrict (hKL : K ⊆ L) (n : ℕ) :
    NeighborhoodCohomology (subsetEmbedding L) n →ₗ[ℤ]
      NeighborhoodCohomology (subsetEmbedding K) n :=
  Module.DirectLimit.lift ℤ (AmbientNeighborhood (subsetEmbedding L))
    (neighborhoodFamily (subsetEmbedding L) n) (restriction (subsetEmbedding L) n)
    (fun U => ofNeighborhood (subsetEmbedding K) n (reindex hKL U))
    (fun U V hUV x => ofNeighborhood_restriction (subsetEmbedding K) n
      (reindex hKL U) (reindex hKL V) (reindex_mono hKL U V hUV) x)

@[simp] theorem restrict_ofNeighborhood (hKL : K ⊆ L) (n : ℕ)
    (U : AmbientNeighborhood (subsetEmbedding L))
    (x : neighborhoodFamily (subsetEmbedding L) n U) :
    restrict hKL n (ofNeighborhood (subsetEmbedding L) n U x) =
      ofNeighborhood (subsetEmbedding K) n (reindex hKL U) x :=
  Module.DirectLimit.lift_of _ _ _

theorem restrict_id (K : Set SphereThree) (n : ℕ) :
    restrict (Subset.refl K) n = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨U,x,rfl⟩ := exists_representative (subsetEmbedding K) n z
  rw [restrict_ofNeighborhood]
  rfl

theorem restrict_comp (hKL : K ⊆ L) (hLM : L ⊆ M) (n : ℕ) :
    (restrict hKL n).comp (restrict hLM n) = restrict (hKL.trans hLM) n := by
  apply LinearMap.ext
  intro z
  obtain ⟨U,x,rfl⟩ := exists_representative (subsetEmbedding M) n z
  simp only [LinearMap.comp_apply, restrict_ofNeighborhood]
  rfl

def complementInclusion (hKL : K ⊆ L) : C(↥(Lᶜ), ↥(Kᶜ)) :=
  ContinuousMap.inclusion (compl_subset_compl.mpr hKL)

theorem complementInclusion_val (hKL : K ⊆ L) (x : ↥(Lᶜ)) :
    (complementInclusion hKL x).val = x.val := rfl

theorem complementInclusion_open (hKL : K ⊆ L) (hL : IsClosed L) :
    IsOpenEmbedding (complementInclusion hKL) :=
  IsOpenEmbedding.inclusion (compl_subset_compl.mpr hKL)
    (hL.isOpen_compl.preimage continuous_subtype_val)

theorem complementInclusion_comp (hKL : K ⊆ L) (hLM : L ⊆ M) :
    (complementInclusion hKL).comp (complementInclusion hLM) =
      complementInclusion (hKL.trans hLM) := rfl

end RauzyN4.IntegralComplementRestriction

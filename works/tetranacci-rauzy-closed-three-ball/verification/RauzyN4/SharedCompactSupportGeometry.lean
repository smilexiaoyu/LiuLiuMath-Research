import RauzyN4.FrozenIntegralDualityNaturalityGoal

noncomputable section
open Set Topology TopologicalSpace Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.SharedCompactSupportGeometry
open IntegralComplementRestriction
open R148IntegerNeighborhoodCohomology R148SphereNeighborhoodCompactCohomology
open R148SphereNeighborhoodSupportComparison
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {K L : Set SphereThree}

def pushSupport (hKL : K ⊆ L) (C : Compacts (Lᶜ : Set SphereThree)) :
    Compacts (Kᶜ : Set SphereThree) :=
  C.map (complementInclusion hKL) (complementInclusion hKL).continuous

/-- Transport changes only the ambient complement subtype. The support
in the original S3 is literally unchanged. -/
theorem same_ambient_neighborhood (hKL : K ⊆ L) (C : Compacts (Lᶜ : Set SphereThree)) :
    neighborhoodOfSupport K (pushSupport hKL C) = neighborhoodOfSupport L C := by
  change (Set.image Subtype.val
    (Set.image (complementInclusion hKL) (C : Set ↥(Lᶜ))))ᶜ =
      (Set.image Subtype.val (C : Set ↥(Lᶜ)))ᶜ
  rw [Set.image_image]
  rfl

theorem reindex_support_le (hKL : K ⊆ L) (C : Compacts (Lᶜ : Set SphereThree)) :
    reindex hKL (supportNeighborhood L C) ≤ supportNeighborhood K (pushSupport hKL C) := by
  change neighborhoodOfSupport K (pushSupport hKL C) ⊆ neighborhoodOfSupport L C
  rw [same_ambient_neighborhood]

/-- This is the identity on ambient points, with the actual two subspace
presentations. No unspecified homeomorphism is substituted. -/
def commonNeighborhoodInclusion (hKL : K ⊆ L) (C : Compacts (Lᶜ : Set SphereThree)) :
    C(neighborhoodOfSupport K (pushSupport hKL C), neighborhoodOfSupport L C) :=
  ContinuousMap.inclusion (reindex_support_le hKL C)

theorem support_compl_mapsTo (hKL : K ⊆ L) (C : Compacts (Lᶜ : Set SphereThree)) :
    MapsTo (complementInclusion hKL) (C : Set ↥(Lᶜ))ᶜ
      (pushSupport hKL C : Set ↥(Kᶜ))ᶜ :=
  mapsTo_iff_image_subset.mpr (image_compl_subset (Set.inclusion_injective (compl_subset_compl.mpr hKL)))

theorem restrict_support_representative (hKL : K ⊆ L)
    (C : Compacts (Lᶜ : Set SphereThree))
    (x : integralSingularCohomology 1 (neighborhoodOfSupport L C)) :
    restrict hKL 1 (ofNeighborhood (subsetEmbedding L) 1 (supportNeighborhood L C) x) =
      ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K (pushSupport hKL C))
        (integralSingularCohomologyMap 1 (commonNeighborhoodInclusion hKL C) x) := by
  rw [restrict_ofNeighborhood]
  exact (ofNeighborhood_restriction (subsetEmbedding K) 1
    (reindex hKL (supportNeighborhood L C)) (supportNeighborhood K (pushSupport hKL C))
    (reindex_support_le hKL C) x).symm

/-- All colimit elements have actual complementary-support representatives.
This is a cofinality conclusion, not a condition on the supplied class. -/
theorem exists_support_representative (K : Set SphereThree)
    (z : NeighborhoodCohomology (subsetEmbedding K) 1) :
    ∃ (C : Compacts (Kᶜ : Set SphereThree))
      (x : integralSingularCohomology 1 (neighborhoodOfSupport K C)),
      ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K C) x = z := by
  obtain ⟨U,x,rfl⟩ := exists_representative (subsetEmbedding K) 1 z
  exact ⟨compactOfNeighborhood K U,
    restriction (subsetEmbedding K) 1 U (supportNeighborhood K (compactOfNeighborhood K U))
      (IntegerDegreeOneComparison.toSupportNeighborhood K U) x,
    ofNeighborhood_restriction (subsetEmbedding K) 1 U
      (supportNeighborhood K (compactOfNeighborhood K U))
      (IntegerDegreeOneComparison.toSupportNeighborhood K U) x⟩

end RauzyN4.SharedCompactSupportGeometry

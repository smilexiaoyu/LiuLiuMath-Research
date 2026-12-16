import RauzyN4.R148SphereNeighborhoodCompactNaturality

/-! The natural square on the actual all-neighborhood and compact-support
colimits. Every arrow is induced by a literal inclusion or extension by zero. -/
noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
open scoped ContinuousMap
namespace RauzyN4.R148SphereNeighborhoodColimitNaturality
open R148AmbientSphereQZCohomology R148InjectiveHomologyDual R148QZHomotopy
open R148QZRelativeCohomology R148QZCompactSupport R148QZCompactSupportOpen
open R148QZCompactSupportOpenNaturality R148SphereNeighborhoodSupportComparison
open R148SphereNeighborhoodCompactCohomology R148PunctureNeighborhoodCohomology
open R148SphereNeighborhoodCompactNaturality
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

theorem stageInverse_nested {K L : Set SphereThree}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L)
    (S : Compacts (Lᶜ : Set SphereThree))
    (x : supportFamily (TopCat.of (Lᶜ : Set SphereThree)) 2 S) :
    (stageConnectingIso K hK (mappedSupport hKL S)).inv
      (extendSupport AmbientSphere hL.isOpen_compl hK.isOpen_compl (complementSubset hKL)
        S (mappedSupport hKL S) (mappedSupport_same hKL S) 2 x) =
    qzSingularCohomologyMap 1 (IntegerHomology.setInclusion (neighborhoodSubset hKL S))
      ((stageConnectingIso L hL S).inv x) := by
  apply (stageConnectingIso K hK (mappedSupport hKL S)).toLinearEquiv.injective
  apply (nestedRestrictionIso AmbientSphere hL.isOpen_compl hK.isOpen_compl
    (complementSubset hKL) S (mappedSupport hKL S) (mappedSupport_same hKL S) 2).toLinearEquiv.injective
  change (nestedRestrictionIso AmbientSphere hL.isOpen_compl hK.isOpen_compl
    (complementSubset hKL) S (mappedSupport hKL S) (mappedSupport_same hKL S) 2).hom
    ((stageConnectingIso K hK (mappedSupport hKL S)).hom
      ((stageConnectingIso K hK (mappedSupport hKL S)).inv _)) =
    (nestedRestrictionIso AmbientSphere hL.isOpen_compl hK.isOpen_compl
    (complementSubset hKL) S (mappedSupport hKL S) (mappedSupport_same hKL S) 2).hom
    ((stageConnectingIso K hK (mappedSupport hKL S)).hom _)
  rw [Iso.inv_hom_id_apply]
  change (nestedRestrictionIso AmbientSphere hL.isOpen_compl hK.isOpen_compl
    (complementSubset hKL) S (mappedSupport hKL S) (mappedSupport_same hKL S) 2).hom
    ((nestedRestrictionIso AmbientSphere hL.isOpen_compl hK.isOpen_compl
    (complementSubset hKL) S (mappedSupport hKL S) (mappedSupport_same hKL S) 2).inv x) = _
  rw [Iso.inv_hom_id_apply, nestedRestrictionIso_hom]
  have h := ConcreteCategory.congr_hom (stageConnecting_nested_square hK hL hKL S)
    ((stageConnectingIso L hL S).inv x)
  change nestedRestriction AmbientSphere (complementSubset hKL) S (mappedSupport hKL S)
    (mappedSupport_same hKL S) 2
    ((stageConnectingIso K hK (mappedSupport hKL S)).hom
      (qzSingularCohomologyMap 1 (IntegerHomology.setInclusion (neighborhoodSubset hKL S))
        ((stageConnectingIso L hL S).inv x))) =
    (stageConnectingIso L hL S).hom ((stageConnectingIso L hL S).inv x) at h
  rw [Iso.inv_hom_id_apply] at h
  exact h.symm

def subsetMap {K L : Set SphereThree} (hKL : K ⊆ L) : C(K, L) :=
  ⟨Set.inclusion hKL, continuous_inclusion hKL⟩

theorem subsetEmbedding_comp {K L : Set SphereThree} (hKL : K ⊆ L) :
    (subsetEmbedding L).comp (subsetMap hKL) = subsetEmbedding K := by
  ext x
  rfl

/-- Actual contravariant restriction on all ambient neighborhoods. -/
def closedNeighborhoodPullback {K L : Set SphereThree} (hKL : K ⊆ L) :
    NeighborhoodCohomology (subsetEmbedding L) 1 →ₗ[R148QZRelativeCohomology.Scalars]
      NeighborhoodCohomology (subsetEmbedding K) 1 :=
  neighborhoodPullback (subsetEmbedding K) (subsetEmbedding L)
    (subsetMap hKL) (subsetEmbedding_comp hKL) 1

theorem toNeighborhood_extensionBetween {K L : Set SphereThree}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L)
    (z : CompactCohomology (TopCat.of (Lᶜ : Set SphereThree)) 2) :
    toNeighborhood K hK
      (extensionBetween AmbientSphere hL.isOpen_compl hK.isOpen_compl (complementSubset hKL) 2 z) =
    closedNeighborhoodPullback hKL (toNeighborhood L hL z) := by
  obtain ⟨S, x, rfl⟩ := exists_support_representative (TopCat.of (Lᶜ : Set SphereThree)) 2 z
  rw [extensionBetween_ofSupport, toNeighborhood_ofSupport, toNeighborhood_ofSupport]
  unfold closedNeighborhoodPullback
  rw [neighborhoodPullback_ofNeighborhood]
  change ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K (mappedSupport hKL S))
    ((stageConnectingIso K hK (mappedSupport hKL S)).inv
      (extendSupport AmbientSphere hL.isOpen_compl hK.isOpen_compl (complementSubset hKL)
        S (mappedSupport hKL S) (mappedSupport_same hKL S) 2 x)) = _
  rw [stageInverse_nested]
  let U := reindexNeighborhood (subsetEmbedding K) (subsetEmbedding L)
    (subsetMap hKL) (subsetEmbedding_comp hKL) (supportNeighborhood L S)
  have hU : U ≤ supportNeighborhood K (mappedSupport hKL S) := neighborhoodSubset hKL S
  exact ofNeighborhood_restriction (subsetEmbedding K) 1 U
    (supportNeighborhood K (mappedSupport hKL S)) hU ((stageConnectingIso L hL S).inv x)

/-- The cohomological Alexander comparison commutes with actual closed-set inclusions. -/
theorem neighborhoodCompactEquiv_naturality {K L : Set SphereThree}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L)
    (z : NeighborhoodCohomology (subsetEmbedding L) 1) :
    neighborhoodCompactEquiv K hK (closedNeighborhoodPullback hKL z) =
      extensionBetween AmbientSphere hL.isOpen_compl hK.isOpen_compl (complementSubset hKL) 2
        (neighborhoodCompactEquiv L hL z) := by
  apply (neighborhoodCompactEquiv K hK).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change closedNeighborhoodPullback hKL z = toNeighborhood K hK _
  rw [toNeighborhood_extensionBetween]
  change closedNeighborhoodPullback hKL z =
    closedNeighborhoodPullback hKL ((neighborhoodCompactEquiv L hL).symm
      (neighborhoodCompactEquiv L hL z))
  rw [LinearEquiv.symm_apply_apply]

end RauzyN4.R148SphereNeighborhoodColimitNaturality

import RauzyN4.IntegerDegreeOneSupport

/-! Actual all-neighborhood integral H1 to compact-support H2 comparison.
Adapted from the accepted top-degree construction; this degree has full
surjectivity because H1(S3;Z)=H2(S3;Z)=0. -/
noncomputable section
open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology
open scoped ContinuousMap
namespace RauzyN4.IntegerDegreeOneComparison
open R148IntegerNeighborhoodCohomology IntegerDegreeOneSupport
open R148PunctureNeighborhoodCohomology (AmbientNeighborhood)
open R148SphereNeighborhoodSupportComparison (neighborhoodOfSupport
  neighborhoodOfSupport_antitone)
open R148SphereNeighborhoodCompactCohomology (subsetEmbedding supportNeighborhood
  supportNeighborhood_mono compactOfNeighborhood supportNeighborhood_compactOf_carrier)
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem compactOfNeighborhood_mono (K : Set SphereThree)
    {U V : AmbientNeighborhood (subsetEmbedding K)} (hUV : U ≤ V) :
    compactOfNeighborhood K U ≤ compactOfNeighborhood K V := by
  intro x hx hxV
  exact hx (hUV hxV)

@[simp] theorem compactOfNeighborhood_supportNeighborhood (K : Set SphereThree)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    compactOfNeighborhood K (supportNeighborhood K L) = L :=
  R148CompactComplementIndex.compactAway_outsideSupport K L

/-- Every neighborhood is already the neighborhood associated to its literal
complementary compact support; this inclusion only adjusts its presentation. -/
theorem toSupportNeighborhood (K : Set SphereThree)
    (U : AmbientNeighborhood (subsetEmbedding K)) :
    U ≤ supportNeighborhood K (compactOfNeighborhood K U) := by
  change (supportNeighborhood K (compactOfNeighborhood K U)).carrier ⊆ U.carrier
  rw [supportNeighborhood_compactOf_carrier]

theorem restriction_trans {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (e : C(X, E)) (n : ℕ) (U V W : AmbientNeighborhood e)
    (hUV : U ≤ V) (hVW : V ≤ W) (x : neighborhoodFamily e n U) :
    restriction e n V W hVW (restriction e n U V hUV x) =
      restriction e n U W (hUV.trans hVW) x := by
  change (integerCohomologyMap n (IntegerHomology.setInclusion hUV) ≫
    integerCohomologyMap n (IntegerHomology.setInclusion hVW)) x =
      integerCohomologyMap n (IntegerHomology.setInclusion _) x
  rw [← integerCohomologyMap_comp, IntegerHomology.setInclusion_comp]

@[simp] theorem restriction_self {X E : Type}
    [TopologicalSpace X] [TopologicalSpace E]
    (e : C(X, E)) (n : ℕ) (U : AmbientNeighborhood e) (hUU : U ≤ U)
    (x : neighborhoodFamily e n U) : restriction e n U U hUU x = x := by
  have hi : IntegerHomology.setInclusion hUU = 𝟙 (TopCat.of U.carrier) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro a
    rfl
  change integerCohomologyMap n (IntegerHomology.setInclusion hUU) x = x
  rw [hi, integerCohomologyMap_id]
  rfl

/-- The naturality square is for the unchanged neighborhood restriction map. -/
theorem stageConnecting_restriction (K : Set SphereThree) (hK : IsClosed K)
    (L M : Compacts (Kᶜ : Set SphereThree)) (hLM : L ≤ M)
    (x : neighborhoodFamily (subsetEmbedding K) 1 (supportNeighborhood K L)) :
    integralRelativeCohomologyMap 2 (ContinuousMap.id ↥(Kᶜ))
      (show MapsTo (ContinuousMap.id ↥(Kᶜ)) (M : Set ↥(Kᶜ))ᶜ (L : Set ↥(Kᶜ))ᶜ from
        compl_subset_compl.mpr hLM) (stageConnecting K hK L x) =
      stageConnecting K hK M
        (restriction (subsetEmbedding K) 1 (supportNeighborhood K L)
          (supportNeighborhood K M) (supportNeighborhood_mono K hLM) x) := by
  exact stageConnecting_naturality K hK L M hLM x

/-- At an arbitrary ambient neighborhood, take its actual complementary
support, then use the actual connecting map followed by actual open excision. -/
def neighborhoodToCompactStage (K : Set SphereThree) (hK : IsClosed K)
    (U : AmbientNeighborhood (subsetEmbedding K)) :
    neighborhoodFamily (subsetEmbedding K) 1 U →ₗ[ℤ]
      integralCompactlySupportedCohomology 2 ↥(Kᶜ) :=
  (integralRelativeToCompactlySupportedCohomology 2 (compactOfNeighborhood K U)).comp
    ((stageConnecting K hK (compactOfNeighborhood K U)).comp
      (restriction (subsetEmbedding K) 1 U
        (supportNeighborhood K (compactOfNeighborhood K U)) (toSupportNeighborhood K U)))

theorem neighborhoodToCompactStage_compatible (K : Set SphereThree) (hK : IsClosed K)
    (U V : AmbientNeighborhood (subsetEmbedding K)) (hUV : U ≤ V)
    (x : neighborhoodFamily (subsetEmbedding K) 1 U) :
    neighborhoodToCompactStage K hK V (restriction (subsetEmbedding K) 1 U V hUV x) =
      neighborhoodToCompactStage K hK U x := by
  let L := compactOfNeighborhood K U
  let M := compactOfNeighborhood K V
  have hLM : L ≤ M := compactOfNeighborhood_mono K hUV
  have hs :
      restriction (subsetEmbedding K) 1 V (supportNeighborhood K M)
          (toSupportNeighborhood K V) (restriction (subsetEmbedding K) 1 U V hUV x) =
        restriction (subsetEmbedding K) 1 (supportNeighborhood K L)
          (supportNeighborhood K M) (supportNeighborhood_mono K hLM)
          (restriction (subsetEmbedding K) 1 U (supportNeighborhood K L)
            (toSupportNeighborhood K U) x) := by
    rw [restriction_trans, restriction_trans]
  exact (congrArg
    (fun a : neighborhoodFamily (subsetEmbedding K) 1 (supportNeighborhood K M) =>
      integralRelativeToCompactlySupportedCohomology 2 M (stageConnecting K hK M a)) hs).trans
    ((congrArg (integralRelativeToCompactlySupportedCohomology 2 M)
      (stageConnecting_restriction K hK L M hLM
        (restriction (subsetEmbedding K) 1 U (supportNeighborhood K L)
          (toSupportNeighborhood K U) x)).symm).trans
      (integralRelativeToCompactlySupportedCohomology_map 2 L M hLM _))

/-- The canonical map from the genuine all-neighborhood colimit to actual
compactly supported integral cohomology of the complement. -/
def neighborhoodToCompact (K : Set SphereThree) (hK : IsClosed K) :
    NeighborhoodCohomology (subsetEmbedding K) 1 →ₗ[ℤ]
      integralCompactlySupportedCohomology 2 ↥(Kᶜ) :=
  Module.DirectLimit.lift ℤ (AmbientNeighborhood (subsetEmbedding K))
    (neighborhoodFamily (subsetEmbedding K) 1) (restriction (subsetEmbedding K) 1)
    (neighborhoodToCompactStage K hK) (neighborhoodToCompactStage_compatible K hK)

@[simp] theorem neighborhoodToCompact_ofNeighborhood (K : Set SphereThree) (hK : IsClosed K)
    (U : AmbientNeighborhood (subsetEmbedding K))
    (x : neighborhoodFamily (subsetEmbedding K) 1 U) :
    neighborhoodToCompact K hK (ofNeighborhood (subsetEmbedding K) 1 U x) =
      integralRelativeToCompactlySupportedCohomology 2 (compactOfNeighborhood K U)
        (stageConnecting K hK (compactOfNeighborhood K U)
          (restriction (subsetEmbedding K) 1 U
            (supportNeighborhood K (compactOfNeighborhood K U)) (toSupportNeighborhood K U) x)) :=
  Module.DirectLimit.lift_of _ _ _

@[simp] theorem neighborhoodToCompact_supportNeighborhood (K : Set SphereThree)
    (hK : IsClosed K) (L : Compacts (Kᶜ : Set SphereThree))
    (x : neighborhoodFamily (subsetEmbedding K) 1 (supportNeighborhood K L)) :
    neighborhoodToCompact K hK
        (ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K L) x) =
      integralRelativeToCompactlySupportedCohomology 2 L (stageConnecting K hK L x) := by
  have haux (M : Compacts (Kᶜ : Set SphereThree))
      (hLM : supportNeighborhood K L ≤ supportNeighborhood K M) (hM : M = L) :
      integralRelativeToCompactlySupportedCohomology 2 M
          (stageConnecting K hK M
            (restriction (subsetEmbedding K) 1 (supportNeighborhood K L)
              (supportNeighborhood K M) hLM x)) =
        integralRelativeToCompactlySupportedCohomology 2 L (stageConnecting K hK L x) := by
    subst M
    exact congrArg
      (fun y : neighborhoodFamily (subsetEmbedding K) 1 (supportNeighborhood K L) =>
        integralRelativeToCompactlySupportedCohomology 2 L (stageConnecting K hK L y))
      (restriction_self (subsetEmbedding K) 1 (supportNeighborhood K L) hLM x)
  exact (neighborhoodToCompact_ofNeighborhood K hK (supportNeighborhood K L) x).trans
    (haux _ (toSupportNeighborhood K (supportNeighborhood K L))
      (compactOfNeighborhood_supportNeighborhood K L))

theorem neighborhoodToCompact_injective (K : Set SphereThree) (hK : IsClosed K) :
    Function.Injective (neighborhoodToCompact K hK) := by
  suffices hzero : ∀ z, neighborhoodToCompact K hK z = 0 → z = 0 by
    intro a b hab
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hab, sub_self]
  intro z hz
  obtain ⟨U, x, rfl⟩ := exists_representative (subsetEmbedding K) 1 z
  rw [neighborhoodToCompact_ofNeighborhood] at hz
  let L := compactOfNeighborhood K U
  let y := restriction (subsetEmbedding K) 1 U (supportNeighborhood K L)
    (toSupportNeighborhood K U) x
  obtain ⟨M, hLM, hM⟩ :=
    (integralRelativeToCompactlySupportedCohomology_eq_zero_iff 2 L
      (stageConnecting K hK L y)).mp hz
  have hy : restriction (subsetEmbedding K) 1 (supportNeighborhood K L)
      (supportNeighborhood K M) (supportNeighborhood_mono K hLM) y = 0 := by
    apply stageConnecting_injective K hK M
    rw [map_zero, ← stageConnecting_restriction K hK L M hLM]
    exact hM
  calc
    ofNeighborhood (subsetEmbedding K) 1 U x =
        ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K L) y :=
      (ofNeighborhood_restriction _ _ _ _ (toSupportNeighborhood K U) x).symm
    _ = ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K M)
        (restriction (subsetEmbedding K) 1 (supportNeighborhood K L)
          (supportNeighborhood K M) (supportNeighborhood_mono K hLM) y) :=
      (ofNeighborhood_restriction _ _ _ _ (supportNeighborhood_mono K hLM) y).symm
    _ = 0 := by rw [hy, map_zero]


theorem neighborhoodToCompact_surjective (K : Set SphereThree) (hK : IsClosed K) :
    Function.Surjective (neighborhoodToCompact K hK) := by
  intro z
  obtain ⟨L,x,rfl⟩ := integralCompactlySupportedCohomology_exists_representative 2 z
  obtain ⟨y,rfl⟩ := stageConnecting_surjective K hK L x
  exact ⟨ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K L) y,
    neighborhoodToCompact_supportNeighborhood K hK L y⟩

def neighborhoodCompactEquiv (K : Set SphereThree) (hK : IsClosed K) :
    NeighborhoodCohomology (subsetEmbedding K) 1 ≃ₗ[ℤ]
      integralCompactlySupportedCohomology 2 (Kᶜ : Set SphereThree) :=
  LinearEquiv.ofBijective (neighborhoodToCompact K hK)
    ⟨neighborhoodToCompact_injective K hK, neighborhoodToCompact_surjective K hK⟩

end RauzyN4.IntegerDegreeOneComparison

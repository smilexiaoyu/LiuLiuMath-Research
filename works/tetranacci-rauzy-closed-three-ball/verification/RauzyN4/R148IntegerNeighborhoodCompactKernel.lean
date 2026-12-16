import RauzyN4.R148IntegerSupportKernel
import RauzyN4.R148IntegerTopCapKernelForget
import RauzyN4.R148IntegerNeighborhoodCohomology
import RauzyN4.R148SphereNeighborhoodCompactCohomology

/-! Integral Alexander comparison for every closed subset of the actual sphere.

The source is the colimit of ordinary integral H² over every actual ambient
open neighborhood.  The target is the kernel of actual extension by zero
followed by forgetting supports to H³(S³; ℤ).  No vanishing of H³(S³) is used.
Every map is induced by the pair connecting homomorphism, open excision,
and the original inclusion maps.  No ANR hypothesis is imposed on K.
-/

noncomputable section
open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology
open scoped ContinuousMap
namespace RauzyN4.R148IntegerNeighborhoodCompactKernel
open R148IntegerNeighborhoodCohomology R148IntegerSupportKernel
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
    (x : neighborhoodFamily (subsetEmbedding K) 2 (supportNeighborhood K L)) :
    integralRelativeCohomologyMap 3 (ContinuousMap.id ↥(Kᶜ))
      (show MapsTo (ContinuousMap.id ↥(Kᶜ)) (M : Set ↥(Kᶜ))ᶜ (L : Set ↥(Kᶜ))ᶜ from
        compl_subset_compl.mpr hLM) (stageConnecting K hK L x) =
      stageConnecting K hK M
        (restriction (subsetEmbedding K) 2 (supportNeighborhood K L)
          (supportNeighborhood K M) (supportNeighborhood_mono K hLM) x) := by
  exact stageConnecting_naturality K hK L M hLM x

/-- At an arbitrary ambient neighborhood, take its actual complementary
support, then use the actual connecting map followed by actual open excision. -/
def neighborhoodToCompactStage (K : Set SphereThree) (hK : IsClosed K)
    (U : AmbientNeighborhood (subsetEmbedding K)) :
    neighborhoodFamily (subsetEmbedding K) 2 U →ₗ[ℤ]
      integralCompactlySupportedCohomology 3 ↥(Kᶜ) :=
  (integralRelativeToCompactlySupportedCohomology 3 (compactOfNeighborhood K U)).comp
    ((stageConnecting K hK (compactOfNeighborhood K U)).comp
      (restriction (subsetEmbedding K) 2 U
        (supportNeighborhood K (compactOfNeighborhood K U)) (toSupportNeighborhood K U)))

theorem neighborhoodToCompactStage_compatible (K : Set SphereThree) (hK : IsClosed K)
    (U V : AmbientNeighborhood (subsetEmbedding K)) (hUV : U ≤ V)
    (x : neighborhoodFamily (subsetEmbedding K) 2 U) :
    neighborhoodToCompactStage K hK V (restriction (subsetEmbedding K) 2 U V hUV x) =
      neighborhoodToCompactStage K hK U x := by
  let L := compactOfNeighborhood K U
  let M := compactOfNeighborhood K V
  have hLM : L ≤ M := compactOfNeighborhood_mono K hUV
  have hs :
      restriction (subsetEmbedding K) 2 V (supportNeighborhood K M)
          (toSupportNeighborhood K V) (restriction (subsetEmbedding K) 2 U V hUV x) =
        restriction (subsetEmbedding K) 2 (supportNeighborhood K L)
          (supportNeighborhood K M) (supportNeighborhood_mono K hLM)
          (restriction (subsetEmbedding K) 2 U (supportNeighborhood K L)
            (toSupportNeighborhood K U) x) := by
    rw [restriction_trans, restriction_trans]
  exact (congrArg
    (fun a : neighborhoodFamily (subsetEmbedding K) 2 (supportNeighborhood K M) =>
      integralRelativeToCompactlySupportedCohomology 3 M (stageConnecting K hK M a)) hs).trans
    ((congrArg (integralRelativeToCompactlySupportedCohomology 3 M)
      (stageConnecting_restriction K hK L M hLM
        (restriction (subsetEmbedding K) 2 U (supportNeighborhood K L)
          (toSupportNeighborhood K U) x)).symm).trans
      (integralRelativeToCompactlySupportedCohomology_map 3 L M hLM _))

/-- The canonical map from the genuine all-neighborhood colimit to actual
compactly supported integral cohomology of the complement. -/
def neighborhoodToCompact (K : Set SphereThree) (hK : IsClosed K) :
    NeighborhoodCohomology (subsetEmbedding K) 2 →ₗ[ℤ]
      integralCompactlySupportedCohomology 3 ↥(Kᶜ) :=
  Module.DirectLimit.lift ℤ (AmbientNeighborhood (subsetEmbedding K))
    (neighborhoodFamily (subsetEmbedding K) 2) (restriction (subsetEmbedding K) 2)
    (neighborhoodToCompactStage K hK) (neighborhoodToCompactStage_compatible K hK)

@[simp] theorem neighborhoodToCompact_ofNeighborhood (K : Set SphereThree) (hK : IsClosed K)
    (U : AmbientNeighborhood (subsetEmbedding K))
    (x : neighborhoodFamily (subsetEmbedding K) 2 U) :
    neighborhoodToCompact K hK (ofNeighborhood (subsetEmbedding K) 2 U x) =
      integralRelativeToCompactlySupportedCohomology 3 (compactOfNeighborhood K U)
        (stageConnecting K hK (compactOfNeighborhood K U)
          (restriction (subsetEmbedding K) 2 U
            (supportNeighborhood K (compactOfNeighborhood K U)) (toSupportNeighborhood K U) x)) :=
  Module.DirectLimit.lift_of _ _ _

@[simp] theorem neighborhoodToCompact_supportNeighborhood (K : Set SphereThree)
    (hK : IsClosed K) (L : Compacts (Kᶜ : Set SphereThree))
    (x : neighborhoodFamily (subsetEmbedding K) 2 (supportNeighborhood K L)) :
    neighborhoodToCompact K hK
        (ofNeighborhood (subsetEmbedding K) 2 (supportNeighborhood K L) x) =
      integralRelativeToCompactlySupportedCohomology 3 L (stageConnecting K hK L x) := by
  have haux (M : Compacts (Kᶜ : Set SphereThree))
      (hLM : supportNeighborhood K L ≤ supportNeighborhood K M) (hM : M = L) :
      integralRelativeToCompactlySupportedCohomology 3 M
          (stageConnecting K hK M
            (restriction (subsetEmbedding K) 2 (supportNeighborhood K L)
              (supportNeighborhood K M) hLM x)) =
        integralRelativeToCompactlySupportedCohomology 3 L (stageConnecting K hK L x) := by
    subst M
    exact congrArg
      (fun y : neighborhoodFamily (subsetEmbedding K) 2 (supportNeighborhood K L) =>
        integralRelativeToCompactlySupportedCohomology 3 L (stageConnecting K hK L y))
      (restriction_self (subsetEmbedding K) 2 (supportNeighborhood K L) hLM x)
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
  obtain ⟨U, x, rfl⟩ := exists_representative (subsetEmbedding K) 2 z
  rw [neighborhoodToCompact_ofNeighborhood] at hz
  let L := compactOfNeighborhood K U
  let y := restriction (subsetEmbedding K) 2 U (supportNeighborhood K L)
    (toSupportNeighborhood K U) x
  obtain ⟨M, hLM, hM⟩ :=
    (integralRelativeToCompactlySupportedCohomology_eq_zero_iff 3 L
      (stageConnecting K hK L y)).mp hz
  have hy : restriction (subsetEmbedding K) 2 (supportNeighborhood K L)
      (supportNeighborhood K M) (supportNeighborhood_mono K hLM) y = 0 := by
    apply stageConnecting_injective K hK M
    rw [map_zero, ← stageConnecting_restriction K hK L M hLM]
    exact hM
  calc
    ofNeighborhood (subsetEmbedding K) 2 U x =
        ofNeighborhood (subsetEmbedding K) 2 (supportNeighborhood K L) y :=
      (ofNeighborhood_restriction _ _ _ _ (toSupportNeighborhood K U) x).symm
    _ = ofNeighborhood (subsetEmbedding K) 2 (supportNeighborhood K M)
        (restriction (subsetEmbedding K) 2 (supportNeighborhood K L)
          (supportNeighborhood K M) (supportNeighborhood_mono K hLM) y) :=
      (ofNeighborhood_restriction _ _ _ _ (supportNeighborhood_mono K hLM) y).symm
    _ = 0 := by rw [hy, map_zero]

theorem extensionForget_neighborhoodToCompact (K : Set SphereThree) (hK : IsClosed K)
    (z : NeighborhoodCohomology (subsetEmbedding K) 2) :
    extensionForget K hK (neighborhoodToCompact K hK z) = 0 := by
  obtain ⟨U, x, rfl⟩ := exists_representative (subsetEmbedding K) 2 z
  rw [neighborhoodToCompact_ofNeighborhood, extensionForget_representative]
  exact (stageExact K hK (compactOfNeighborhood K U)).apply_apply_eq_zero _

/-- The actual extension-and-forget kernel, with H³(S³; ℤ) retained. -/
abbrev CompactExtensionKernel (K : Set SphereThree) (hK : IsClosed K) :=
  LinearMap.ker (extensionForget K hK)

/-- Keep the kernel module used by the actual top-cap comparison. -/
instance (priority := 1100) compactExtensionKernelModule
    (K : Set SphereThree) (hK : IsClosed K) : Module ℤ (CompactExtensionKernel K hK) :=
  R148IntegerTopCapKernelForget.extensionForgetKernelModule K hK

def neighborhoodToCompactKernel (K : Set SphereThree) (hK : IsClosed K) :
    NeighborhoodCohomology (subsetEmbedding K) 2 →ₗ[ℤ] CompactExtensionKernel K hK :=
  (neighborhoodToCompact K hK).codRestrict (CompactExtensionKernel K hK)
    (extensionForget_neighborhoodToCompact K hK)

@[simp] theorem neighborhoodToCompactKernel_val (K : Set SphereThree) (hK : IsClosed K)
    (z : NeighborhoodCohomology (subsetEmbedding K) 2) :
    (neighborhoodToCompactKernel K hK z).val = neighborhoodToCompact K hK z := rfl

theorem neighborhoodToCompactKernel_bijective (K : Set SphereThree) (hK : IsClosed K) :
    Function.Bijective (neighborhoodToCompactKernel K hK) := by
  constructor
  · intro x y hxy
    apply neighborhoodToCompact_injective K hK
    exact congrArg Subtype.val hxy
  · intro z
    obtain ⟨L, a, ha⟩ := integralCompactlySupportedCohomology_exists_representative 3 z.val
    have hzero : stageForget K hK L a = 0 := by
      rw [← extensionForget_representative, ha]
      exact z.property
    obtain ⟨x, hx⟩ := (stageExact K hK L a).mp hzero
    refine ⟨ofNeighborhood (subsetEmbedding K) 2 (supportNeighborhood K L) x, ?_⟩
    apply Subtype.ext
    change neighborhoodToCompact K hK _ = z.val
    rw [neighborhoodToCompact_supportNeighborhood, hx]
    exact ha

/-- Integral Alexander comparison for every actual closed compactum in S³.
Its forward map is the actual all-neighborhood connecting map above. -/
def neighborhoodCompactKernelEquiv (K : Set SphereThree) (hK : IsClosed K) :
    NeighborhoodCohomology (subsetEmbedding K) 2 ≃ₗ[ℤ] CompactExtensionKernel K hK :=
  LinearEquiv.ofBijective (neighborhoodToCompactKernel K hK)
    (neighborhoodToCompactKernel_bijective K hK)

@[simp] theorem neighborhoodCompactKernelEquiv_val (K : Set SphereThree) (hK : IsClosed K)
    (z : NeighborhoodCohomology (subsetEmbedding K) 2) :
    (neighborhoodCompactKernelEquiv K hK z).val = neighborhoodToCompact K hK z := rfl

/-- Literal formula on a representative from any ambient open neighborhood. -/
@[simp] theorem neighborhoodCompactKernelEquiv_ofNeighborhood (K : Set SphereThree)
    (hK : IsClosed K) (U : AmbientNeighborhood (subsetEmbedding K))
    (x : neighborhoodFamily (subsetEmbedding K) 2 U) :
    (neighborhoodCompactKernelEquiv K hK
      (ofNeighborhood (subsetEmbedding K) 2 U x)).val =
        integralRelativeToCompactlySupportedCohomology 3 (compactOfNeighborhood K U)
          (stageConnecting K hK (compactOfNeighborhood K U)
            (restriction (subsetEmbedding K) 2 U
              (supportNeighborhood K (compactOfNeighborhood K U))
                (toSupportNeighborhood K U) x)) :=
  neighborhoodToCompact_ofNeighborhood K hK U x

/-- Literal representative formula at every compact support in the complement. -/
@[simp] theorem neighborhoodCompactKernelEquiv_supportNeighborhood (K : Set SphereThree)
    (hK : IsClosed K) (L : Compacts (Kᶜ : Set SphereThree))
    (x : neighborhoodFamily (subsetEmbedding K) 2 (supportNeighborhood K L)) :
    (neighborhoodCompactKernelEquiv K hK
      (ofNeighborhood (subsetEmbedding K) 2 (supportNeighborhood K L) x)).val =
        integralRelativeToCompactlySupportedCohomology 3 L (stageConnecting K hK L x) :=
  neighborhoodToCompact_supportNeighborhood K hK L x

end RauzyN4.R148IntegerNeighborhoodCompactKernel

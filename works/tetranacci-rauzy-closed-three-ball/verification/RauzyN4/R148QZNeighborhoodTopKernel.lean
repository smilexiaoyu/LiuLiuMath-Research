import RauzyN4.R148QZSupportKernel
import RauzyN4.R148SphereNeighborhoodCompactCohomology

/-! The top-degree Q/Z neighborhood map for every closed subset of the actual sphere.

The source is the colimit of ordinary Q/Z H² over every actual ambient
open neighborhood.  The actual compact-support target retains the extension-and-forget map to
H³(S³; Q/Z), and the image lies in its kernel.  No vanishing of H³(S³) is used.
Every map is induced by the pair connecting homomorphism, open excision,
and the original inclusion maps.  No ANR hypothesis is imposed on K.
-/

noncomputable section
open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology
open scoped ContinuousMap
namespace RauzyN4.R148QZNeighborhoodTopKernel
open R148PunctureNeighborhoodCohomology R148QZSupportKernel R148QZCompactSupport
open R148InjectiveHomologyDual R148QZHomotopy
open R148SphereNeighborhoodSupportComparison (neighborhoodOfSupport
  neighborhoodOfSupport_antitone)
open R148SphereNeighborhoodCompactCohomology (subsetEmbedding supportNeighborhood
  supportNeighborhood_mono compactOfNeighborhood supportNeighborhood_compactOf_carrier)
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev QZScalars := R148QZRelativeCohomology.Scalars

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
  change (qzSingularCohomologyMap n (IntegerHomology.setInclusion hUV) ≫
    qzSingularCohomologyMap n (IntegerHomology.setInclusion hVW)) x =
      qzSingularCohomologyMap n (IntegerHomology.setInclusion _) x
  rw [← qzSingularCohomologyMap_comp, IntegerHomology.setInclusion_comp]

@[simp] theorem restriction_self {X E : Type}
    [TopologicalSpace X] [TopologicalSpace E]
    (e : C(X, E)) (n : ℕ) (U : AmbientNeighborhood e) (hUU : U ≤ U)
    (x : neighborhoodFamily e n U) : restriction e n U U hUU x = x := by
  have hi : IntegerHomology.setInclusion hUU = 𝟙 (TopCat.of U.carrier) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro a
    rfl
  change qzSingularCohomologyMap n (IntegerHomology.setInclusion hUU) x = x
  rw [hi, qzSingularCohomologyMap_id]
  rfl

/-- The naturality square is for the unchanged neighborhood restriction map. -/
theorem stageConnecting_restriction (K : Set SphereThree) (hK : IsClosed K)
    (L M : Compacts (Kᶜ : Set SphereThree)) (hLM : L ≤ M)
    (x : neighborhoodFamily (subsetEmbedding K) 2 (supportNeighborhood K L)) :
    supportMap (TopCat.of (Kᶜ : Set SphereThree)) 3 L M hLM
        (stageConnecting K hK L x) =
      stageConnecting K hK M
        (restriction (subsetEmbedding K) 2 (supportNeighborhood K L)
          (supportNeighborhood K M) (supportNeighborhood_mono K hLM) x) := by
  exact stageConnecting_naturality K hK L M hLM x

/-- At an arbitrary ambient neighborhood, take its actual complementary
support, then use the actual connecting map followed by actual open excision. -/
def neighborhoodToCompactStage (K : Set SphereThree) (hK : IsClosed K)
    (U : AmbientNeighborhood (subsetEmbedding K)) :
    neighborhoodFamily (subsetEmbedding K) 2 U →ₗ[QZScalars]
      CompactCohomology (TopCat.of (Kᶜ : Set SphereThree)) 3 :=
  (ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 3 (compactOfNeighborhood K U)).comp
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
      ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 3 M (stageConnecting K hK M a)) hs).trans
    ((congrArg (ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 3 M)
      (stageConnecting_restriction K hK L M hLM
        (restriction (subsetEmbedding K) 2 U (supportNeighborhood K L)
          (toSupportNeighborhood K U) x)).symm).trans
      (ofSupport_map (TopCat.of (Kᶜ : Set SphereThree)) 3 L M hLM _))

/-- The canonical map from the genuine all-neighborhood colimit to actual
compactly supported Q/Z cohomology of the complement. -/
def neighborhoodToCompact (K : Set SphereThree) (hK : IsClosed K) :
    NeighborhoodCohomology (subsetEmbedding K) 2 →ₗ[QZScalars]
      CompactCohomology (TopCat.of (Kᶜ : Set SphereThree)) 3 :=
  Module.DirectLimit.lift QZScalars (AmbientNeighborhood (subsetEmbedding K))
    (neighborhoodFamily (subsetEmbedding K) 2) (restriction (subsetEmbedding K) 2)
    (neighborhoodToCompactStage K hK) (neighborhoodToCompactStage_compatible K hK)

@[simp] theorem neighborhoodToCompact_ofNeighborhood (K : Set SphereThree) (hK : IsClosed K)
    (U : AmbientNeighborhood (subsetEmbedding K))
    (x : neighborhoodFamily (subsetEmbedding K) 2 U) :
    neighborhoodToCompact K hK (ofNeighborhood (subsetEmbedding K) 2 U x) =
      ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 3 (compactOfNeighborhood K U)
        (stageConnecting K hK (compactOfNeighborhood K U)
          (restriction (subsetEmbedding K) 2 U
            (supportNeighborhood K (compactOfNeighborhood K U)) (toSupportNeighborhood K U) x)) :=
  Module.DirectLimit.lift_of _ _ _

@[simp] theorem neighborhoodToCompact_supportNeighborhood (K : Set SphereThree)
    (hK : IsClosed K) (L : Compacts (Kᶜ : Set SphereThree))
    (x : neighborhoodFamily (subsetEmbedding K) 2 (supportNeighborhood K L)) :
    neighborhoodToCompact K hK
        (ofNeighborhood (subsetEmbedding K) 2 (supportNeighborhood K L) x) =
      ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 3 L (stageConnecting K hK L x) := by
  have haux (M : Compacts (Kᶜ : Set SphereThree))
      (hLM : supportNeighborhood K L ≤ supportNeighborhood K M) (hM : M = L) :
      ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 3 M
          (stageConnecting K hK M
            (restriction (subsetEmbedding K) 2 (supportNeighborhood K L)
              (supportNeighborhood K M) hLM x)) =
        ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 3 L (stageConnecting K hK L x) := by
    subst M
    exact congrArg
      (fun y : neighborhoodFamily (subsetEmbedding K) 2 (supportNeighborhood K L) =>
        ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 3 L (stageConnecting K hK L y))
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
    (ofSupport_eq_zero_iff (TopCat.of (Kᶜ : Set SphereThree)) 3 L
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
  rw [neighborhoodToCompact_ofNeighborhood]
  exact extensionForget_stageRepresentative K hK (compactOfNeighborhood K U) _

/-- If extension-and-forget is injective for the actual complement, every
class in the actual all-neighborhood H² colimit is zero. -/
theorem neighborhoodCohomology_subsingleton_of_extensionForget_injective
    (K : Set SphereThree) (hK : IsClosed K)
    (hinj : Function.Injective (extensionForget K hK)) :
    Subsingleton (NeighborhoodCohomology (subsetEmbedding K) 2) := by
  constructor
  intro x y
  apply neighborhoodToCompact_injective K hK
  apply hinj
  rw [extensionForget_neighborhoodToCompact, extensionForget_neighborhoodToCompact]

/-- The same actual vanishing statement, in categorical form. -/
theorem neighborhoodCohomology_isZero_of_extensionForget_injective
    (K : Set SphereThree) (hK : IsClosed K)
    (hinj : Function.Injective (extensionForget K hK)) :
    CategoryTheory.Limits.IsZero
      (ModuleCat.of QZScalars (NeighborhoodCohomology (subsetEmbedding K) 2)) := by
  letI := neighborhoodCohomology_subsingleton_of_extensionForget_injective K hK hinj
  exact ModuleCat.isZero_of_subsingleton _

/-- The vanishing is witnessed inside a genuinely smaller ambient open
neighborhood for each original representative. -/
theorem restriction_eventually_zero_of_extensionForget_injective
    (K : Set SphereThree) (hK : IsClosed K)
    (hinj : Function.Injective (extensionForget K hK))
    (U : AmbientNeighborhood (subsetEmbedding K))
    (x : neighborhoodFamily (subsetEmbedding K) 2 U) :
    ∃ (V : AmbientNeighborhood (subsetEmbedding K)) (hUV : U ≤ V),
      restriction (subsetEmbedding K) 2 U V hUV x = 0 := by
  letI := neighborhoodCohomology_subsingleton_of_extensionForget_injective K hK hinj
  exact (ofNeighborhood_eq_zero_iff (subsetEmbedding K) 2 U x).mp (Subsingleton.elim _ _)

end RauzyN4.R148QZNeighborhoodTopKernel

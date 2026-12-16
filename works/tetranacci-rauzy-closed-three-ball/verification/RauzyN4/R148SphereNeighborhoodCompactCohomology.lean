import RauzyN4.R148SphereNeighborhoodSupportComparison
import RauzyN4.R148PunctureNeighborhoodCohomology

/-! The actual all-neighborhood colimit of H¹(K; Q/Z), in its ambient
model, is H²_c(S³ \ K; Q/Z).  This uses the actual pair connecting maps
and open excision, without a Poincare-duality premise. -/
noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
open scoped ContinuousMap
namespace RauzyN4.R148SphereNeighborhoodCompactCohomology
open R148AmbientSphereQZCohomology R148InjectiveHomologyDual R148QZHomotopy
open R148QZRelativeCohomology R148QZCompactSupport R148QZCompactSupportOpen
open R148SphereNeighborhoodSupportComparison R148PunctureNeighborhoodCohomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
local instance compactDecidableEq (K : Set SphereThree) : DecidableEq (Compacts (Kᶜ : Set SphereThree)) := Classical.decEq _

def subsetEmbedding (K : Set SphereThree) : C(K, SphereThree) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def supportNeighborhood (K : Set SphereThree) (L : Compacts (Kᶜ : Set SphereThree)) :
    AmbientNeighborhood (subsetEmbedding K) where
  carrier := neighborhoodOfSupport K L
  isOpen := neighborhoodOfSupport_isOpen K L
  contains := by
    rintro x ⟨y, rfl⟩
    exact subset_neighborhoodOfSupport K L y.property

theorem supportNeighborhood_mono (K : Set SphereThree)
    {L M : Compacts (Kᶜ : Set SphereThree)} (hLM : L ≤ M) :
    supportNeighborhood K L ≤ supportNeighborhood K M :=
  neighborhoodOfSupport_antitone K hLM

def compactOfNeighborhood (K : Set SphereThree) (U : AmbientNeighborhood (subsetEmbedding K)) :
    Compacts (Kᶜ : Set SphereThree) :=
  R148CompactComplementIndex.compactAway K
    ⟨⟨U.carrier, U.isOpen⟩, fun x hx => U.contains ⟨⟨x, hx⟩, rfl⟩⟩

theorem supportNeighborhood_compactOf_carrier (K : Set SphereThree)
    (U : AmbientNeighborhood (subsetEmbedding K)) :
    (supportNeighborhood K (compactOfNeighborhood K U)).carrier = U.carrier := by
  change (R148CompactComplementIndex.ambientSupport
    (R148CompactComplementIndex.compactAway K _))ᶜ = U.carrier
  rw [R148CompactComplementIndex.ambientSupport_compactAway, compl_compl]
  rfl

theorem supportNeighborhood_cofinal (K : Set SphereThree)
    (U : AmbientNeighborhood (subsetEmbedding K)) :
    ∃ L, U ≤ supportNeighborhood K L := by
  refine ⟨compactOfNeighborhood K U, ?_⟩
  change (supportNeighborhood K (compactOfNeighborhood K U)).carrier ⊆ U.carrier
  rw [supportNeighborhood_compactOf_carrier]

theorem stageInverse_compatible (K : Set SphereThree) (hK : IsClosed K)
    (L M : Compacts (Kᶜ : Set SphereThree)) (hLM : L ≤ M)
    (x : supportFamily (TopCat.of (Kᶜ : Set SphereThree)) 2 L) :
    (stageConnectingIso K hK M).inv
      (supportMap (TopCat.of (Kᶜ : Set SphereThree)) 2 L M hLM x) =
    restriction (subsetEmbedding K) 1 (supportNeighborhood K L) (supportNeighborhood K M)
      (supportNeighborhood_mono K hLM) ((stageConnectingIso K hK L).inv x) := by
  apply (stageConnectingIso K hK M).toLinearEquiv.injective
  have h := ConcreteCategory.congr_hom (stageConnectingIso_naturality K hK L M hLM)
    ((stageConnectingIso K hK L).inv x)
  change supportMap (TopCat.of (Kᶜ : Set SphereThree)) 2 L M hLM
    ((stageConnectingIso K hK L).hom ((stageConnectingIso K hK L).inv x)) =
      (stageConnectingIso K hK M).hom
        (restriction (subsetEmbedding K) 1 (supportNeighborhood K L) (supportNeighborhood K M)
          (supportNeighborhood_mono K hLM) ((stageConnectingIso K hK L).inv x)) at h
  change (stageConnectingIso K hK M).hom ((stageConnectingIso K hK M).inv _) = _
  rw [Iso.inv_hom_id_apply] at h ⊢
  exact h

/-- The inverse of the neighborhood-to-support comparison, on literal representatives. -/
def toNeighborhood (K : Set SphereThree) (hK : IsClosed K) :
    CompactCohomology (TopCat.of (Kᶜ : Set SphereThree)) 2 →ₗ[R148QZRelativeCohomology.Scalars]
      NeighborhoodCohomology (subsetEmbedding K) 1 :=
  Module.DirectLimit.lift R148QZRelativeCohomology.Scalars
    (Compacts (Kᶜ : Set SphereThree))
    (supportFamily (TopCat.of (Kᶜ : Set SphereThree)) 2)
    (supportMap (TopCat.of (Kᶜ : Set SphereThree)) 2)
    (fun L => (ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K L)).comp
      (stageConnectingIso K hK L).inv.hom)
    (fun L M hLM x =>
      (congrArg (ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K M))
        (stageInverse_compatible K hK L M hLM x)).trans
      (ofNeighborhood_restriction (subsetEmbedding K) 1
        (supportNeighborhood K L) (supportNeighborhood K M)
        (supportNeighborhood_mono K hLM) ((stageConnectingIso K hK L).inv x)))

@[simp] theorem toNeighborhood_ofSupport (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) (x : supportFamily (TopCat.of (Kᶜ : Set SphereThree)) 2 L) :
    toNeighborhood K hK (ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 2 L x) =
      ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K L)
        ((stageConnectingIso K hK L).inv x) :=
  Module.DirectLimit.lift_of _ _ _

theorem toNeighborhood_surjective (K : Set SphereThree) (hK : IsClosed K) :
    Function.Surjective (toNeighborhood K hK) := by
  intro z
  obtain ⟨U, x, rfl⟩ := exists_representative (subsetEmbedding K) 1 z
  obtain ⟨L, hUL⟩ := supportNeighborhood_cofinal K U
  let y := restriction (subsetEmbedding K) 1 U (supportNeighborhood K L) hUL x
  refine ⟨ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 2 L
    ((stageConnectingIso K hK L).hom y), ?_⟩
  rw [toNeighborhood_ofSupport]
  simp only [Iso.hom_inv_id_apply]
  exact ofNeighborhood_restriction _ _ _ _ hUL x

theorem toNeighborhood_injective (K : Set SphereThree) (hK : IsClosed K) :
    Function.Injective (toNeighborhood K hK) := by
  suffices hzero : ∀ z, toNeighborhood K hK z = 0 → z = 0 by
    intro a b hab
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hab, sub_self]
  intro z hz
  obtain ⟨L, x, rfl⟩ := exists_support_representative (TopCat.of (Kᶜ : Set SphereThree)) 2 z
  rw [toNeighborhood_ofSupport] at hz
  obtain ⟨U, hLU, hxU⟩ := (ofNeighborhood_eq_zero_iff _ _ _ _).mp hz
  obtain ⟨M, hUM⟩ := supportNeighborhood_cofinal K U
  let N := L ⊔ M
  have hLN : L ≤ N := le_sup_left
  have hMN : M ≤ N := le_sup_right
  have hUN : U ≤ supportNeighborhood K N := hUM.trans (supportNeighborhood_mono K hMN)
  have hn : restriction (subsetEmbedding K) 1 (supportNeighborhood K L)
      (supportNeighborhood K N) (supportNeighborhood_mono K hLN)
      ((stageConnectingIso K hK L).inv x) = 0 := by
    have hc : restriction (subsetEmbedding K) 1 U (supportNeighborhood K N) hUN
        (restriction (subsetEmbedding K) 1 (supportNeighborhood K L) U hLU
          ((stageConnectingIso K hK L).inv x)) =
        restriction (subsetEmbedding K) 1 (supportNeighborhood K L) (supportNeighborhood K N)
          (supportNeighborhood_mono K hLN) ((stageConnectingIso K hK L).inv x) := by
      change (qzSingularCohomologyMap 1 (IntegerHomology.setInclusion hLU) ≫
        qzSingularCohomologyMap 1 (IntegerHomology.setInclusion hUN)) _ =
          qzSingularCohomologyMap 1 (IntegerHomology.setInclusion _) _
      rw [← qzSingularCohomologyMap_comp, IntegerHomology.setInclusion_comp]
    rw [← hc, hxU, map_zero]
  have hs : supportMap (TopCat.of (Kᶜ : Set SphereThree)) 2 L N hLN x = 0 := by
    apply (stageConnectingIso K hK N).symm.toLinearEquiv.injective
    change (stageConnectingIso K hK N).inv (supportMap (TopCat.of (Kᶜ : Set SphereThree)) 2 L N hLN x) =
      (stageConnectingIso K hK N).inv 0
    rw [map_zero]
    exact (stageInverse_compatible K hK L N hLN x).trans hn
  exact (ofSupport_eq_zero_iff _ _ L x).mpr ⟨N, hLN, hs⟩

/-- Genuine neighborhood-colimit Alexander comparison before cap duality. -/
def neighborhoodCompactEquiv (K : Set SphereThree) (hK : IsClosed K) :
    NeighborhoodCohomology (subsetEmbedding K) 1 ≃ₗ[R148QZRelativeCohomology.Scalars]
      CompactCohomology (TopCat.of (Kᶜ : Set SphereThree)) 2 :=
  (LinearEquiv.ofBijective (toNeighborhood K hK)
    ⟨toNeighborhood_injective K hK, toNeighborhood_surjective K hK⟩).symm

@[simp] theorem neighborhoodCompactEquiv_stage (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree))
    (x : neighborhoodFamily (subsetEmbedding K) 1 (supportNeighborhood K L)) :
    neighborhoodCompactEquiv K hK (ofNeighborhood (subsetEmbedding K) 1 (supportNeighborhood K L) x) =
      ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 2 L ((stageConnectingIso K hK L).hom x) := by
  apply (neighborhoodCompactEquiv K hK).symm.injective
  simp only [LinearEquiv.symm_apply_apply]
  change _ = toNeighborhood K hK _
  rw [toNeighborhood_ofSupport]
  rw [Iso.hom_inv_id_apply]

end RauzyN4.R148SphereNeighborhoodCompactCohomology

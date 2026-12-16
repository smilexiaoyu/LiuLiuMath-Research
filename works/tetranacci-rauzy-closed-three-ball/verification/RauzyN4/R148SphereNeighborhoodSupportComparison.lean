import RauzyN4.R148AmbientSphereQZCohomology
import RauzyN4.R148CompactComplementIndex
import RauzyN4.R148QZCompactSupportOpen

/-! Actual neighborhood-to-compact-support stage comparison in S³.

Every compact support L in the complement of a closed K determines the
literal ambient neighborhood S³ minus L of K. The pair connecting map and
actual open excision identify its H¹ with the relative H² at support L.
The square for enlarging L is proved for the unchanged restriction maps.
This is the cohomological stage comparison, before any global cap duality.
-/
noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148SphereNeighborhoodSupportComparison
open R148AmbientSphereQZCohomology R148InjectiveHomologyDual
open R148QZRelativeCohomology R148QZCompactSupport R148QZCompactSupportOpen
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- The actual ambient neighborhood complementary to the named support. -/
def neighborhoodOfSupport (K : Set SphereThree) (L : Compacts (Kᶜ : Set SphereThree)) :
    Set SphereThree := (supportInAmbient AmbientSphere Kᶜ L : Set SphereThree)ᶜ

theorem neighborhoodOfSupport_eq_index (K : Set SphereThree)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    neighborhoodOfSupport K L =
      ((R148CompactComplementIndex.outsideSupport K L).val : Set SphereThree) := rfl

theorem neighborhoodOfSupport_isOpen (K : Set SphereThree)
    (L : Compacts (Kᶜ : Set SphereThree)) : IsOpen (neighborhoodOfSupport K L) :=
  (supportInAmbient AmbientSphere Kᶜ L).isCompact.isClosed.isOpen_compl

theorem subset_neighborhoodOfSupport (K : Set SphereThree)
    (L : Compacts (Kᶜ : Set SphereThree)) : K ⊆ neighborhoodOfSupport K L :=
  (R148CompactComplementIndex.outsideSupport K L).property

theorem neighborhoodOfSupport_antitone (K : Set SphereThree)
    {L M : Compacts (Kᶜ : Set SphereThree)} (hLM : L ≤ M) :
    neighborhoodOfSupport K M ⊆ neighborhoodOfSupport K L :=
  compl_subset_compl.mpr (supportInAmbient_mono AmbientSphere Kᶜ hLM)

/-- Forward map is the actual pair connecting map followed by actual excision. -/
def stageConnectingIso (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    qzSingularCohomology (TopCat.of (neighborhoodOfSupport K L)) 1 ≅
      supportModule (TopCat.of (Kᶜ : Set SphereThree)) 2 L :=
  spherePairConnectingIso (neighborhoodOfSupport K L) ≪≫
    supportRestrictionIso AmbientSphere Kᶜ hK.isOpen_compl 2 L

@[simp] theorem stageConnectingIso_hom (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    (stageConnectingIso K hK L).hom =
      qzConnecting AmbientSphere (neighborhoodOfSupport K L) 1 ≫
        supportRestriction AmbientSphere Kᶜ 2 L := rfl

/-- The square uses actual neighborhood restriction and actual support enlargement. -/
@[reassoc] theorem stageConnectingIso_naturality (K : Set SphereThree) (hK : IsClosed K)
    (L M : Compacts (Kᶜ : Set SphereThree)) (hLM : L ≤ M) :
    (stageConnectingIso K hK L).hom ≫
        ModuleCat.ofHom (supportMap (TopCat.of (Kᶜ : Set SphereThree)) 2 L M hLM) =
      qzSingularCohomologyMap 1
        (IntegerHomology.subspaceMap (𝟙 AmbientSphere)
          (neighborhoodOfSupport_antitone K hLM)) ≫
        (stageConnectingIso K hK M).hom := by
  have he := supportRestriction_naturality AmbientSphere Kᶜ 2 L M hLM
  have hc := spherePairConnectingIso_subset_naturality
    (neighborhoodOfSupport_antitone K hLM)
  simp only [stageConnectingIso, Iso.trans_hom, supportRestrictionIso_hom]
  rw [Category.assoc, he, ← Category.assoc]
  change ((spherePairConnectingIso (neighborhoodOfSupport K L)).hom ≫
    qzRelativeCohomologyMap (𝟙 AmbientSphere) (neighborhoodOfSupport_antitone K hLM) 2) ≫
      supportRestriction AmbientSphere Kᶜ 2 M = _
  rw [hc, Category.assoc]

end RauzyN4.R148SphereNeighborhoodSupportComparison

import RauzyN4.R148SphereNeighborhoodSupportComparison
import RauzyN4.R148QZCompactSupportForget

/-! The degree-two-to-three Q/Z support stage in the actual sphere.

The stage is the genuine relative connecting morphism followed by the
genuine open-excision restriction to a compact support in the complement.
Only its injectivity and the fact that extension followed by forgetting
supports kills the stage are recorded here; no assertion about ambient
degree-three cohomology is made.
-/
noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace RauzyN4.R148QZSupportKernel

open R148AmbientSphereQZCohomology
open R148InjectiveHomologyDual R148QZHomotopy
open R148QZRelativeCohomology R148QZCompactSupport R148QZCompactSupportOpen
open R148QZCompactSupportForget
open R148SphereNeighborhoodSupportComparison

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/- The actual connecting map followed by actual open excision. -/
def stageConnecting (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    qzSingularCohomology (TopCat.of (neighborhoodOfSupport K L)) 2 →ₗ[Scalars]
      supportFamily (TopCat.of (Kᶜ : Set SphereThree)) 3 L :=
  (supportRestrictionIso AmbientSphere (Kᶜ : Set SphereThree)
      hK.isOpen_compl 3 L).hom.hom.comp
    (qzConnecting AmbientSphere (neighborhoodOfSupport K L) 2).hom

/- The preceding ambient H² term is zero, so the actual δ₂ is injective. -/
theorem stageConnecting_injective (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    Function.Injective (stageConnecting K hK L) := by
  letI : Subsingleton (qzSingularCohomology AmbientSphere 2) :=
    ModuleCat.subsingleton_of_isZero sphereH2IsZero
  have hδ : Function.Exact
      (qzSingularCohomologyMap 2
        (IntegerHomology.inclusion AmbientSphere
          (neighborhoodOfSupport K L)))
      (qzConnecting AmbientSphere (neighborhoodOfSupport K L) 2) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((qzPairSequence_shortExact AmbientSphere
        (neighborhoodOfSupport K L)).homology_exact₃ 2 3 (by simp))
  have hδinj : Function.Injective
      (qzConnecting AmbientSphere (neighborhoodOfSupport K L) 2) := by
    suffices hz : ∀ x, qzConnecting AmbientSphere
        (neighborhoodOfSupport K L) 2 x = 0 → x = 0 by
      intro x y hxy
      exact sub_eq_zero.mp (hz (x - y) (by rw [map_sub, hxy, sub_self]))
    intro x hx
    obtain ⟨a, rfl⟩ := (hδ x).mp hx
    rw [Subsingleton.elim a 0, map_zero]
  have hrestr : Function.Injective
      (supportRestrictionIso AmbientSphere (Kᶜ : Set SphereThree)
        hK.isOpen_compl 3 L).hom.hom :=
    (ModuleCat.mono_iff_injective
      (supportRestrictionIso AmbientSphere (Kᶜ : Set SphereThree)
        hK.isOpen_compl 3 L).hom).mp inferInstance
  change Function.Injective
    ((supportRestrictionIso AmbientSphere (Kᶜ : Set SphereThree)
      hK.isOpen_compl 3 L).hom.hom.comp
      (qzConnecting AmbientSphere (neighborhoodOfSupport K L) 2).hom)
  exact hrestr.comp hδinj

/- The stage commutes with enlargement of the literal compact support. -/
theorem stageConnecting_naturality (K : Set SphereThree) (hK : IsClosed K)
    (L M : Compacts (Kᶜ : Set SphereThree)) (hLM : L ≤ M)
    (x : qzSingularCohomology (TopCat.of (neighborhoodOfSupport K L)) 2) :
    supportMap (TopCat.of (Kᶜ : Set SphereThree)) 3 L M hLM
        (stageConnecting K hK L x) =
      stageConnecting K hK M
        (qzSingularCohomologyMap 2
          (IntegerHomology.subspaceMap (𝟙 AmbientSphere)
            (neighborhoodOfSupport_antitone K hLM)) x) := by
  have he := supportRestriction_naturality AmbientSphere
    (Kᶜ : Set SphereThree) 3 L M hLM
  have hc := qzConnecting_naturality (𝟙 AmbientSphere)
    (neighborhoodOfSupport_antitone K hLM) 2
  have hcat :
      qzConnecting AmbientSphere (neighborhoodOfSupport K L) 2 ≫
          (supportRestrictionIso AmbientSphere (Kᶜ : Set SphereThree)
            hK.isOpen_compl 3 L).hom ≫
          ModuleCat.ofHom (supportMap (TopCat.of (Kᶜ : Set SphereThree))
            3 L M hLM) =
        qzSingularCohomologyMap 2
            (IntegerHomology.subspaceMap (𝟙 AmbientSphere)
              (neighborhoodOfSupport_antitone K hLM)) ≫
          qzConnecting AmbientSphere (neighborhoodOfSupport K M) 2 ≫
          (supportRestrictionIso AmbientSphere (Kᶜ : Set SphereThree)
            hK.isOpen_compl 3 M).hom := by
    simp only [supportRestrictionIso_hom]
    rw [he, ← Category.assoc]
    change
      (qzConnecting AmbientSphere (neighborhoodOfSupport K L) 2 ≫
          qzRelativeCohomologyMap (𝟙 AmbientSphere)
            (neighborhoodOfSupport_antitone K hLM) 3) ≫
        supportRestriction AmbientSphere (Kᶜ : Set SphereThree) 3 M = _
    rw [hc, Category.assoc]
  exact ConcreteCategory.congr_hom hcat x

/- Extension by zero followed by forgetting supports, on a stage
representative, is the relative-to-absolute zero composite. -/
def extensionForget (K : Set SphereThree) (hK : IsClosed K) :
    CompactCohomology (TopCat.of (Kᶜ : Set SphereThree)) 3 →ₗ[Scalars]
      qzSingularCohomology AmbientSphere 3 :=
  (R148QZCompactSupportForget.forget AmbientSphere 3).comp
    (extensionByZero AmbientSphere (Kᶜ : Set SphereThree)
      hK.isOpen_compl 3)

theorem extensionForget_stageRepresentative (K : Set SphereThree)
    (hK : IsClosed K) (L : Compacts (Kᶜ : Set SphereThree))
    (x : qzSingularCohomology (TopCat.of (neighborhoodOfSupport K L)) 2) :
    extensionForget K hK
        (ofSupport (TopCat.of (Kᶜ : Set SphereThree)) 3 L
          (stageConnecting K hK L x)) = 0 := by
  rw [extensionForget, LinearMap.comp_apply]
  simp only [stageConnecting, supportRestrictionIso_hom,
    LinearMap.comp_apply]
  rw [extensionByZero_of_restriction, forget_ofSupport]
  change qzRelativeToAbsolute AmbientSphere (neighborhoodOfSupport K L) 3
      ((qzConnecting AmbientSphere (neighborhoodOfSupport K L) 2) x) = 0
  exact ConcreteCategory.congr_hom
    (qzConnecting_comp AmbientSphere (neighborhoodOfSupport K L) 2) x

end RauzyN4.R148QZSupportKernel

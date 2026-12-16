import RauzyN4.R148BoundaryAbsoluteHomology
import RauzyN4.R148QZRelativeCohomology
import RauzyN4.R148ActualSphereCompactification

/-! The actual ambient S³ cohomology and the actual pair connecting map.

The fixed integer sphere calculation and the explicit coefficient comparison
supply the vanishing hypotheses for the already proved Q/Z pair sequence.
For every literal subspace A of this sphere, H¹(A;Q/Z) is thereby identified
with H²(S³,A;Q/Z), naturally for the actual inclusions. This is the pair-sequence
part of the later compactum argument; no compact-support PD or Alexander
identification is assumed or asserted here. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open DifferentialGeometry.Topology
namespace RauzyN4.R148AmbientSphereQZCohomology
open R148InjectiveHomologyDual R148QZRelativeCohomology
set_option autoImplicit false
set_option Elab.async false

abbrev AmbientSphere := TopCat.of SphereThree

/-- This is the actual integer singular group, with the project's Z model. -/
theorem sphereIntegerPositiveIsZero (k : ℕ) (hk : 0 < k) (hk3 : k ≠ 3) :
    IsZero (IntegerHomology.homology AmbientSphere k) := by
  let e := moduleCatIsoLinearEquiv
    (R148BoundaryAbsoluteHomology.integerCoefficientIso k SphereThree)
  letI : Subsingleton (integralSingularHomology k SphereThree) :=
    integralSphereHomology_subsingleton 3 k (EuclideanSpace ℝ (Fin 4))
      (by simp) (Nat.ne_of_gt hk) hk3
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩

/-- Injective UCT supplies the actual Q/Z cohomology vanishing. -/
theorem spherePositiveCohomologyIsZero (k : ℕ) (hk : 0 < k) (hk3 : k ≠ 3) :
    IsZero (qzSingularCohomology AmbientSphere k) :=
  (qzSingularCohomology_isZero_iff AmbientSphere k).mpr
    (sphereIntegerPositiveIsZero k hk hk3)

theorem sphereH1IsZero : IsZero (qzSingularCohomology AmbientSphere 1) :=
  spherePositiveCohomologyIsZero 1 (by omega) (by omega)

theorem sphereH2IsZero : IsZero (qzSingularCohomology AmbientSphere 2) :=
  spherePositiveCohomologyIsZero 2 (by omega) (by omega)

/-- The isomorphism is the connecting morphism of the actual pair cochain SES. -/
def spherePairConnectingIso (A : Set SphereThree) :
    qzSingularCohomology (TopCat.of A) 1 ≅
      qzRelativeCohomology AmbientSphere A 2 :=
  qzConnectingIso AmbientSphere A 1 sphereH1IsZero sphereH2IsZero

@[simp] theorem spherePairConnectingIso_hom (A : Set SphereThree) :
    (spherePairConnectingIso A).hom = qzConnecting AmbientSphere A 1 := rfl

/-- Naturality uses the specified actual ambient map and actual subspace map. -/
@[reassoc] theorem spherePairConnectingIso_naturality
    {A B : Set SphereThree} (f : AmbientSphere ⟶ AmbientSphere)
    (hf : Set.MapsTo f A B) :
    (spherePairConnectingIso B).hom ≫ qzRelativeCohomologyMap f hf 2 =
      qzSingularCohomologyMap 1 (IntegerHomology.subspaceMap f hf) ≫
        (spherePairConnectingIso A).hom :=
  qzConnectingIso_naturality f hf 1 sphereH1IsZero sphereH2IsZero
    sphereH1IsZero sphereH2IsZero

/-- In particular, both horizontal maps for nested subsets are the literal
restriction maps, not isomorphisms chosen separately at each subset. -/
@[reassoc] theorem spherePairConnectingIso_subset_naturality
    {A B : Set SphereThree} (hAB : A ⊆ B) :
    (spherePairConnectingIso B).hom ≫
        qzRelativeCohomologyMap (𝟙 AmbientSphere) hAB 2 =
      qzSingularCohomologyMap 1 (IntegerHomology.subspaceMap (𝟙 AmbientSphere) hAB) ≫
        (spherePairConnectingIso A).hom :=
  spherePairConnectingIso_naturality (𝟙 AmbientSphere) hAB

end RauzyN4.R148AmbientSphereQZCohomology

import RauzyN4.R148SphereNeighborhoodCompactCohomology
import RauzyN4.R148QZCompactSupportOpenNaturality

/-! Naturality for the actual neighborhood/compact-support comparison.
The support is transported by the literal inclusion of complements. -/
noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
open scoped ContinuousMap
namespace RauzyN4.R148SphereNeighborhoodCompactNaturality
open R148AmbientSphereQZCohomology R148InjectiveHomologyDual R148QZHomotopy
open R148QZRelativeCohomology R148QZCompactSupport R148QZCompactSupportOpen R148QZExcision
open R148QZCompactSupportOpenNaturality R148SphereNeighborhoodSupportComparison
open R148SphereNeighborhoodCompactCohomology R148PunctureNeighborhoodCohomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

def complementSubset {K L : Set SphereThree} (hKL : K ⊆ L) : Lᶜ ⊆ Kᶜ :=
  compl_subset_compl.mpr hKL

def mappedSupport {K L : Set SphereThree} (hKL : K ⊆ L)
    (S : Compacts (Lᶜ : Set SphereThree)) : Compacts (Kᶜ : Set SphereThree) :=
  targetSupport AmbientSphere (complementSubset hKL) S

theorem mappedSupport_same {K L : Set SphereThree} (hKL : K ⊆ L)
    (S : Compacts (Lᶜ : Set SphereThree)) :
    supportInAmbient AmbientSphere Lᶜ S = supportInAmbient AmbientSphere Kᶜ (mappedSupport hKL S) :=
  targetSupport_same AmbientSphere (complementSubset hKL) S

theorem neighborhood_mappedSupport {K L : Set SphereThree} (hKL : K ⊆ L)
    (S : Compacts (Lᶜ : Set SphereThree)) :
    neighborhoodOfSupport K (mappedSupport hKL S) = neighborhoodOfSupport L S :=
  congrArg (fun T : Compacts AmbientSphere => (T : Set SphereThree)ᶜ) (mappedSupport_same hKL S).symm

def neighborhoodSubset {K L : Set SphereThree} (hKL : K ⊆ L)
    (S : Compacts (Lᶜ : Set SphereThree)) :
    neighborhoodOfSupport K (mappedSupport hKL S) ⊆ neighborhoodOfSupport L S :=
  (neighborhood_mappedSupport hKL S).subset

/-- The true relative-pair square for the two copies of one ambient support. -/
theorem supportRestriction_nested_square {K L : Set SphereThree} (hKL : K ⊆ L)
    (S : Compacts (Lᶜ : Set SphereThree)) :
    qzRelativeCohomologyMap (𝟙 AmbientSphere) (neighborhoodSubset hKL S) 2 ≫
      supportRestriction AmbientSphere Kᶜ 2 (mappedSupport hKL S) ≫
      nestedRestriction AmbientSphere (complementSubset hKL) S (mappedSupport hKL S)
        (mappedSupport_same hKL S) 2 =
    supportRestriction AmbientSphere Lᶜ 2 S := by
  unfold supportRestriction nestedRestriction
  rw [← qzRelativeCohomologyMap_comp, ← qzRelativeCohomologyMap_comp]
  apply qzRelativePullback_congr
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

/-- Both arrows are the actual inclusions, followed by actual relative restriction. -/
@[reassoc] theorem stageConnecting_nested_square {K L : Set SphereThree}
    (hK : IsClosed K) (hL : IsClosed L) (hKL : K ⊆ L)
    (S : Compacts (Lᶜ : Set SphereThree)) :
    qzSingularCohomologyMap 1 (IntegerHomology.setInclusion (neighborhoodSubset hKL S)) ≫
      (stageConnectingIso K hK (mappedSupport hKL S)).hom ≫
      nestedRestriction AmbientSphere (complementSubset hKL) S (mappedSupport hKL S)
        (mappedSupport_same hKL S) 2 =
    (stageConnectingIso L hL S).hom := by
  have hc := spherePairConnectingIso_subset_naturality (neighborhoodSubset hKL S)
  change qzSingularCohomologyMap 1 (IntegerHomology.setInclusion (neighborhoodSubset hKL S)) ≫
    (spherePairConnectingIso (neighborhoodOfSupport K (mappedSupport hKL S))).hom ≫
    supportRestriction AmbientSphere Kᶜ 2 (mappedSupport hKL S) ≫
    nestedRestriction AmbientSphere (complementSubset hKL) S (mappedSupport hKL S)
      (mappedSupport_same hKL S) 2 =
    (spherePairConnectingIso (neighborhoodOfSupport L S)).hom ≫
      supportRestriction AmbientSphere Lᶜ 2 S
  have hc' : qzSingularCohomologyMap 1
      (IntegerHomology.setInclusion (neighborhoodSubset hKL S)) ≫
      (spherePairConnectingIso (neighborhoodOfSupport K (mappedSupport hKL S))).hom =
    (spherePairConnectingIso (neighborhoodOfSupport L S)).hom ≫
      qzRelativeCohomologyMap (𝟙 AmbientSphere) (neighborhoodSubset hKL S) 2 := hc.symm
  rw [← Category.assoc, ← Category.assoc, hc']
  simp only [Category.assoc]
  rw [supportRestriction_nested_square]

end RauzyN4.R148SphereNeighborhoodCompactNaturality

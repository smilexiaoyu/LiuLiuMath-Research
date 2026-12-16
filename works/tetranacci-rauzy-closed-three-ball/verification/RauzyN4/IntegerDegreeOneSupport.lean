import RauzyN4.FrozenIntegralComplementDegreeOneGoal

/-! Degree (1,2) version of the accepted original support-stage proof.
The ambient sphere still has dimension THREE. Both H1 and H2 of S3 vanish,
so this lower-degree connecting map is bijective, unlike the top-degree case. -/
noncomputable section
open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology
namespace RauzyN4.IntegerDegreeOneSupport
open R148SphereNeighborhoodSupportComparison
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def complementInclusion (K : Set SphereThree) : ContinuousMap ↥(Kᶜ) SphereThree :=
  singularSubspaceInclusion Kᶜ

theorem complementInclusion_open (K : Set SphereThree) (hK : IsClosed K) :
    _root_.Topology.IsOpenEmbedding (complementInclusion K) :=
  hK.isOpen_compl.isOpenEmbedding_subtypeVal

def stageExcision (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    integralRelativeCohomology 2 (neighborhoodOfSupport K L) ≃ₗ[ℤ]
      integralRelativeCohomology 2 (L : Set ↥(Kᶜ))ᶜ :=
  LinearEquiv.ofBijective
    (integralRelativeCohomologyMap 2 (complementInclusion K)
      (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)))
    (integralRelativeCohomologyMap_bijective_of_isOpenEmbedding 2
      (complementInclusion K) (complementInclusion_open K hK) L)

def stageConnecting (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    integralSingularCohomology 1 (neighborhoodOfSupport K L) →ₗ[ℤ]
      integralRelativeCohomology 2 (L : Set ↥(Kᶜ))ᶜ :=
  (stageExcision K hK L).toLinearMap.comp
    (integralRelativeCohomologyConnecting 1 (neighborhoodOfSupport K L))

def stageForget (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    integralRelativeCohomology 2 (L : Set ↥(Kᶜ))ᶜ →ₗ[ℤ]
      integralSingularCohomology 2 SphereThree :=
  (integralRelativeToAbsoluteCohomology 2 (neighborhoodOfSupport K L)).comp
    (stageExcision K hK L).symm.toLinearMap

theorem stageExact (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    Function.Exact (stageConnecting K hK L) (stageForget K hK L) := by
  intro y
  change integralRelativeToAbsoluteCohomology 2 (neighborhoodOfSupport K L)
    ((stageExcision K hK L).symm y) = 0 ↔ _
  rw [integralRelativeCohomology_exact_relative 1 (neighborhoodOfSupport K L)
    ((stageExcision K hK L).symm y)]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (congrArg (stageExcision K hK L) hx).trans
      ((stageExcision K hK L).apply_symm_apply y)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, ((stageExcision K hK L).symm_apply_apply _).symm⟩

theorem stageConnecting_injective (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    Function.Injective (stageConnecting K hK L) := by
  letI : Subsingleton (integralSingularCohomology 1 SphereThree) :=
    integralSphereCohomology_subsingleton 3 1 (EuclideanSpace ℝ (Fin 4))
      (by simp) (by omega) (by omega)
  have hi : Function.Injective
      (integralRelativeCohomologyConnecting 1 (neighborhoodOfSupport K L)) := by
    suffices hz : ∀ x, integralRelativeCohomologyConnecting 1
        (neighborhoodOfSupport K L) x = 0 → x = 0 by
      intro x y hxy
      exact sub_eq_zero.mp (hz (x - y) (by rw [map_sub, hxy, sub_self]))
    intro x hx
    obtain ⟨a, rfl⟩ :=
      (integralRelativeCohomology_exact_subspace 1 (neighborhoodOfSupport K L) x).mp hx
    rw [Subsingleton.elim a 0, map_zero]
  exact (stageExcision K hK L).injective.comp hi

theorem stageExcision_naturality (K : Set SphereThree) (hK : IsClosed K)
    (L M : Compacts (Kᶜ : Set SphereThree)) (hLM : L ≤ M)
    (x : integralRelativeCohomology 2 (neighborhoodOfSupport K L)) :
    integralRelativeCohomologyMap 2 (ContinuousMap.id ↥(Kᶜ))
      (show MapsTo (ContinuousMap.id ↥(Kᶜ)) (M : Set ↥(Kᶜ))ᶜ (L : Set ↥(Kᶜ))ᶜ from
        compl_subset_compl.mpr hLM) ((stageExcision K hK L) x) =
      stageExcision K hK M
        (integralRelativeCohomologyMap 2 (ContinuousMap.id SphereThree)
          (neighborhoodOfSupport_antitone K hLM) x) := by
  have h₁ := integralRelativeCohomologyMap_comp 2 (complementInclusion K)
    (ContinuousMap.id SphereThree)
    (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective) :
      MapsTo (complementInclusion K) (M : Set ↥(Kᶜ))ᶜ (neighborhoodOfSupport K M))
    (neighborhoodOfSupport_antitone K hLM)
  have h₂ := integralRelativeCohomologyMap_comp 2 (ContinuousMap.id ↥(Kᶜ))
    (complementInclusion K) (compl_subset_compl.mpr hLM)
    (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective) :
      MapsTo (complementInclusion K) (L : Set ↥(Kᶜ))ᶜ (neighborhoodOfSupport K L))
  exact LinearMap.congr_fun (h₂.symm.trans h₁) x

theorem stageConnecting_naturality (K : Set SphereThree) (hK : IsClosed K)
    (L M : Compacts (Kᶜ : Set SphereThree)) (hLM : L ≤ M)
    (x : integralSingularCohomology 1 (neighborhoodOfSupport K L)) :
    integralRelativeCohomologyMap 2 (ContinuousMap.id ↥(Kᶜ))
      (show MapsTo (ContinuousMap.id ↥(Kᶜ)) (M : Set ↥(Kᶜ))ᶜ (L : Set ↥(Kᶜ))ᶜ from
        compl_subset_compl.mpr hLM) (stageConnecting K hK L x) =
      stageConnecting K hK M
        (integralSingularCohomologyMap 1
          (singularPairRestriction (ContinuousMap.id SphereThree)
            (neighborhoodOfSupport_antitone K hLM)) x) := by
  simp only [stageConnecting, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [stageExcision_naturality K hK L M hLM]
  exact congrArg (stageExcision K hK M)
    (LinearMap.congr_fun (integralRelativeCohomologyConnecting_natural 1
      (ContinuousMap.id SphereThree) (neighborhoodOfSupport_antitone K hLM)) x)


theorem stageConnecting_surjective (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) : Function.Surjective (stageConnecting K hK L) := by
  letI : Subsingleton (integralSingularCohomology 1 SphereThree) :=
    integralSphereCohomology_subsingleton 3 1 (EuclideanSpace ℝ (Fin 4))
      (by simp) (by omega) (by omega)
  letI : Subsingleton (integralSingularCohomology 2 SphereThree) :=
    integralSphereCohomology_subsingleton 3 2 (EuclideanSpace ℝ (Fin 4))
      (by simp) (by omega) (by omega)
  exact (stageExcision K hK L).surjective.comp
    (integralRelativeCohomologyConnecting_bijective 1 (neighborhoodOfSupport K L)).surjective

end RauzyN4.IntegerDegreeOneSupport

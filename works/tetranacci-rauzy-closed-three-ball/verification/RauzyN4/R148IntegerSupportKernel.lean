import RauzyN4.R148SphereNeighborhoodSupportComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereCohomologyVanishing
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CompactlySupportedCohomology.OpenEmbedding

/-! The top-degree support stage of integral Alexander comparison.
The target is the kernel of the genuine relative-to-absolute map: H³(S³)
does not vanish.  This file makes no component-count or recognition assumption. -/
noncomputable section
open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology
namespace RauzyN4.R148IntegerSupportKernel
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
    integralRelativeCohomology 3 (neighborhoodOfSupport K L) ≃ₗ[ℤ]
      integralRelativeCohomology 3 (L : Set ↥(Kᶜ))ᶜ :=
  LinearEquiv.ofBijective
    (integralRelativeCohomologyMap 3 (complementInclusion K)
      (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective)))
    (integralRelativeCohomologyMap_bijective_of_isOpenEmbedding 3
      (complementInclusion K) (complementInclusion_open K hK) L)

def stageConnecting (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    integralSingularCohomology 2 (neighborhoodOfSupport K L) →ₗ[ℤ]
      integralRelativeCohomology 3 (L : Set ↥(Kᶜ))ᶜ :=
  (stageExcision K hK L).toLinearMap.comp
    (integralRelativeCohomologyConnecting 2 (neighborhoodOfSupport K L))

def stageForget (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    integralRelativeCohomology 3 (L : Set ↥(Kᶜ))ᶜ →ₗ[ℤ]
      integralSingularCohomology 3 SphereThree :=
  (integralRelativeToAbsoluteCohomology 3 (neighborhoodOfSupport K L)).comp
    (stageExcision K hK L).symm.toLinearMap

theorem stageExact (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree)) :
    Function.Exact (stageConnecting K hK L) (stageForget K hK L) := by
  intro y
  change integralRelativeToAbsoluteCohomology 3 (neighborhoodOfSupport K L)
    ((stageExcision K hK L).symm y) = 0 ↔ _
  rw [integralRelativeCohomology_exact_relative 2 (neighborhoodOfSupport K L)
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
  letI : Subsingleton (integralSingularCohomology 2 SphereThree) :=
    integralSphereCohomology_subsingleton 3 2 (EuclideanSpace ℝ (Fin 4))
      (by simp) (by omega) (by omega)
  have hi : Function.Injective
      (integralRelativeCohomologyConnecting 2 (neighborhoodOfSupport K L)) := by
    suffices hz : ∀ x, integralRelativeCohomologyConnecting 2
        (neighborhoodOfSupport K L) x = 0 → x = 0 by
      intro x y hxy
      exact sub_eq_zero.mp (hz (x - y) (by rw [map_sub, hxy, sub_self]))
    intro x hx
    obtain ⟨a, rfl⟩ :=
      (integralRelativeCohomology_exact_subspace 2 (neighborhoodOfSupport K L) x).mp hx
    rw [Subsingleton.elim a 0, map_zero]
  exact (stageExcision K hK L).injective.comp hi

theorem stageExcision_naturality (K : Set SphereThree) (hK : IsClosed K)
    (L M : Compacts (Kᶜ : Set SphereThree)) (hLM : L ≤ M)
    (x : integralRelativeCohomology 3 (neighborhoodOfSupport K L)) :
    integralRelativeCohomologyMap 3 (ContinuousMap.id ↥(Kᶜ))
      (show MapsTo (ContinuousMap.id ↥(Kᶜ)) (M : Set ↥(Kᶜ))ᶜ (L : Set ↥(Kᶜ))ᶜ from
        compl_subset_compl.mpr hLM) ((stageExcision K hK L) x) =
      stageExcision K hK M
        (integralRelativeCohomologyMap 3 (ContinuousMap.id SphereThree)
          (neighborhoodOfSupport_antitone K hLM) x) := by
  have h₁ := integralRelativeCohomologyMap_comp 3 (complementInclusion K)
    (ContinuousMap.id SphereThree)
    (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective) :
      MapsTo (complementInclusion K) (M : Set ↥(Kᶜ))ᶜ (neighborhoodOfSupport K M))
    (neighborhoodOfSupport_antitone K hLM)
  have h₂ := integralRelativeCohomologyMap_comp 3 (ContinuousMap.id ↥(Kᶜ))
    (complementInclusion K) (compl_subset_compl.mpr hLM)
    (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective) :
      MapsTo (complementInclusion K) (L : Set ↥(Kᶜ))ᶜ (neighborhoodOfSupport K L))
  exact LinearMap.congr_fun (h₂.symm.trans h₁) x

theorem stageConnecting_naturality (K : Set SphereThree) (hK : IsClosed K)
    (L M : Compacts (Kᶜ : Set SphereThree)) (hLM : L ≤ M)
    (x : integralSingularCohomology 2 (neighborhoodOfSupport K L)) :
    integralRelativeCohomologyMap 3 (ContinuousMap.id ↥(Kᶜ))
      (show MapsTo (ContinuousMap.id ↥(Kᶜ)) (M : Set ↥(Kᶜ))ᶜ (L : Set ↥(Kᶜ))ᶜ from
        compl_subset_compl.mpr hLM) (stageConnecting K hK L x) =
      stageConnecting K hK M
        (integralSingularCohomologyMap 2
          (singularPairRestriction (ContinuousMap.id SphereThree)
            (neighborhoodOfSupport_antitone K hLM)) x) := by
  simp only [stageConnecting, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [stageExcision_naturality K hK L M hLM]
  exact congrArg (stageExcision K hK M)
    (LinearMap.congr_fun (integralRelativeCohomologyConnecting_natural 2
      (ContinuousMap.id SphereThree) (neighborhoodOfSupport_antitone K hLM)) x)

def extensionForget (K : Set SphereThree) (hK : IsClosed K) :
    integralCompactlySupportedCohomology 3 ↥(Kᶜ) →ₗ[ℤ]
      integralSingularCohomology 3 SphereThree :=
  (integralCompactlySupportedToSingularCohomology 3 SphereThree).comp
    (integralCompactlySupportedCohomologyPushforward 3 (complementInclusion K)
      (complementInclusion_open K hK))

theorem extensionForget_representative (K : Set SphereThree) (hK : IsClosed K)
    (L : Compacts (Kᶜ : Set SphereThree))
    (x : integralRelativeCohomology 3 (L : Set ↥(Kᶜ))ᶜ) :
    extensionForget K hK (integralRelativeToCompactlySupportedCohomology 3 L x) =
      stageForget K hK L x := by
  obtain ⟨y, rfl⟩ := (stageExcision K hK L).surjective x
  have hp := integralCompactlySupportedCohomologyPushforward_relative 3
    (complementInclusion K) (complementInclusion_open K hK) L y
  have hleft := (congrArg (integralCompactlySupportedToSingularCohomology 3 SphereThree)
    hp).trans (integralCompactlySupportedToSingularCohomology_representative 3
      (L.map (complementInclusion K) (complementInclusion K).continuous) y)
  have hright := congrArg (integralRelativeToAbsoluteCohomology 3 (neighborhoodOfSupport K L))
    ((stageExcision K hK L).symm_apply_apply y)
  exact hleft.trans hright.symm

end RauzyN4.R148IntegerSupportKernel

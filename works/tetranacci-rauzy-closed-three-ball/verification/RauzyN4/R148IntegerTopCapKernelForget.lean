import RauzyN4.R148IntegerTopCapKernel
import RauzyN4.R148IntegerSupportKernel

/-!
The actual top-cap kernel comparison with target H³(S³).

The preceding top-cap module uses the literal univ subtype as its whole
ambient open set. Here its target is transported by the actual univ
inclusion pushforward followed by compact-support forgetting. The map is
bijective because its pullback along the univ homeomorphism is the actual
compact-support forget isomorphism on a compact space.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open DifferentialGeometry.Topology

namespace RauzyN4.R148IntegerTopCapKernelForget

open R148IntegerTopCapKernel R148IntegerSupportKernel R148BoundaryAbsoluteHomology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def wholeSphereInclusion : C((univ : Set SphereThree), SphereThree) :=
  singularSubspaceInclusion univ

theorem wholeSphereInclusion_open :
    _root_.Topology.IsOpenEmbedding wholeSphereInclusion :=
  isOpen_univ.isOpenEmbedding_subtypeVal

/-- This is the actual whole-open pushforward followed by actual forgetting. -/
def wholeSphereTargetMap :
    integralCompactlySupportedCohomology 3 (univ : Set SphereThree) →ₗ[ℤ]
      integralSingularCohomology 3 SphereThree :=
  (integralCompactlySupportedToSingularCohomology 3 SphereThree).comp
    (integralCompactlySupportedCohomologyPushforward 3 wholeSphereInclusion
      wholeSphereInclusion_open)

theorem wholeSphereTargetMap_pullback
    (a : integralCompactlySupportedCohomology 3 (univ : Set SphereThree)) :
    integralSingularCohomologyMap 3 wholeSphereInclusion (wholeSphereTargetMap a) =
      integralCompactlySupportedToSingularCohomology 3 (univ : Set SphereThree) a :=
  LinearMap.congr_fun
    (integralCompactlySupportedCohomologyPushforward_forget 3 wholeSphereInclusion
      wholeSphereInclusion_open) a

theorem wholeSphereTargetMap_bijective : Function.Bijective wholeSphereTargetMap := by
  letI : CompactSpace (univ : Set SphereThree) :=
    isCompact_iff_compactSpace.mp isCompact_univ
  have hp : Function.Bijective (integralSingularCohomologyMap 3 wholeSphereInclusion) :=
    integralSingularCohomologyMap_bijective_of_homotopyEquiv
      (Homeomorph.Set.univ SphereThree).toHomotopyEquiv 3
  have hf := integralCompactlySupportedToSingularCohomology_bijective
    (X := (univ : Set SphereThree)) 3
  constructor
  · intro a b hab
    apply hf.injective
    calc
      _ = integralSingularCohomologyMap 3 wholeSphereInclusion (wholeSphereTargetMap a) :=
        (wholeSphereTargetMap_pullback a).symm
      _ = integralSingularCohomologyMap 3 wholeSphereInclusion (wholeSphereTargetMap b) :=
        congrArg (integralSingularCohomologyMap 3 wholeSphereInclusion) hab
      _ = _ := wholeSphereTargetMap_pullback b
  · intro b
    obtain ⟨a, ha⟩ := hf.surjective (integralSingularCohomologyMap 3 wholeSphereInclusion b)
    exact ⟨a, hp.injective ((wholeSphereTargetMap_pullback a).trans ha)⟩

/-- The target equivalence is specified by its actual map, not chosen abstractly. -/
def wholeSphereTargetEquiv :
    integralCompactlySupportedCohomology 3 (univ : Set SphereThree) ≃ₗ[ℤ]
      integralSingularCohomology 3 SphereThree :=
  LinearEquiv.ofBijective wholeSphereTargetMap wholeSphereTargetMap_bijective

/-- Composition of the actual open embeddings gives precisely the support
module's extensionForget, with no change to its representative maps. -/
theorem extensionForget_factor (K : Set SphereThree) (hK : IsClosed K) :
    extensionForget K hK =
      wholeSphereTargetMap.comp (extensionToSphere Kᶜ hK.isOpen_compl) := by
  ext a
  have h := LinearMap.congr_fun
    (integralCompactlySupportedCohomologyPushforward_comp 3
      (ContinuousMap.inclusion (subset_univ Kᶜ)) wholeSphereInclusion
      (_root_.Topology.IsOpenEmbedding.inclusion (subset_univ Kᶜ)
        (hK.isOpen_compl.preimage continuous_subtype_val)) wholeSphereInclusion_open) a
  exact congrArg (integralCompactlySupportedToSingularCohomology 3 SphereThree) h

theorem extensionForget_kernel_eq (K : Set SphereThree) (hK : IsClosed K) :
    LinearMap.ker (extensionForget K hK) =
      LinearMap.ker (extensionToSphere Kᶜ hK.isOpen_compl) := by
  ext a
  change extensionForget K hK a = 0 ↔ extensionToSphere Kᶜ hK.isOpen_compl a = 0
  rw [extensionForget_factor, LinearMap.comp_apply]
  exact wholeSphereTargetEquiv.map_eq_zero_iff

instance extensionForgetKernelModule (K : Set SphereThree) (hK : IsClosed K) :
    Module ℤ (LinearMap.ker (extensionForget K hK)) :=
  (LinearMap.ker (extensionForget K hK)).module

/-- This first kernel equivalence keeps exactly the same compact-support class. -/
def extensionForgetKernelEquiv (K : Set SphereThree) (hK : IsClosed K) :
    LinearMap.ker (extensionForget K hK) ≃ₗ[ℤ]
      LinearMap.ker (extensionToSphere Kᶜ hK.isOpen_compl) := by
  simpa only [extensionForgetKernelModule, extensionToSphereKernelModule] using
    LinearEquiv.ofEq _ _ (extensionForget_kernel_eq K hK)

@[simp] theorem extensionForgetKernelEquiv_val
    (K : Set SphereThree) (hK : IsClosed K) (a : LinearMap.ker (extensionForget K hK)) :
    (extensionForgetKernelEquiv K hK a).val = a.val := rfl

/-- The exact kernel requested by the integer neighborhood connecting construction. -/
def sphereThreeExtensionForgetKernelReducedIso (K : Set SphereThree) (hK : IsClosed K) :
    ModuleCat.of ℤ (LinearMap.ker (extensionForget K hK)) ≅
      SphereSeparation.reducedSingularH0 (TopCat.of ↥(Kᶜ)) :=
  (extensionForgetKernelEquiv K hK).toModuleIso ≪≫
    sphereThreeExtensionKernelReducedIso Kᶜ hK.isOpen_compl

/-- The final image in actual integer H0 is the original cap class, followed
by the explicit natural integer coefficient comparison. -/
theorem sphereThreeExtensionForgetKernelReducedIso_hom_ι_apply
    (K : Set SphereThree) (hK : IsClosed K) (a : LinearMap.ker (extensionForget K hK)) :
    kernel.ι (integerAugmentation ↥(Kᶜ))
        ((sphereThreeExtensionForgetKernelReducedIso K hK).hom a) =
      (integerCoefficientIso 0 ↥(Kᶜ)).hom
        ((sphereThreeOpenHc3H0 Kᶜ hK.isOpen_compl).duality a.val) := by
  exact sphereThreeExtensionKernelReducedIso_hom_ι_apply Kᶜ hK.isOpen_compl
    (extensionForgetKernelEquiv K hK a)

end RauzyN4.R148IntegerTopCapKernelForget

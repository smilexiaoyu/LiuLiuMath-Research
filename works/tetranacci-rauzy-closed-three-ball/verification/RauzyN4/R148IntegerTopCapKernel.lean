import RauzyN4.R148AmbientCapNaturality
import RauzyN4.R148BoundaryAbsoluteHomology
import RauzyN4.R148QZReducedH0
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ReducedZero
import DifferentialGeometry.Topology.SphereSeparation.ReducedH0

/-!
The kernel of actual integer top-degree extension by zero on an open
subset of the standard three-sphere.

The cap maps are the accepted ambient-orientation cap dualities. Their
naturality compares the actual compact-support extension with the actual
H0 inclusion. The target sphere is path connected, so this inclusion has
exactly the augmentation kernel of its source.

The final coefficient bridge uses the actual map to a point and both
augmentation naturality squares. It does not identify two independently
chosen H0 bases. No Alexander theorem or property of a removed compactum
is assumed here.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open DifferentialGeometry.Topology
open scoped Manifold

namespace RauzyN4.R148IntegerTopCapKernel

open R148AmbientOrientation R148AmbientCapNaturality R148BoundaryAbsoluteHomology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-! The actual ambient integer cap family in degrees (3,0). -/

def sphereThreeOpenHc3H0 (U : Set SphereThree) (hU : IsOpen U) :
    OpenCapDuality 3 0 sphereThreeOrientation U hU :=
  openCapDualityOfAbsolute (E := EuclideanSpace ℝ (Fin 3)) 3 0 (by simp)
    sphereThreeOrientation U hU

theorem sphereThree_open_Hc3_H0_natural
    (U V : Set SphereThree) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    (integralSingularHomologyMap 0 (ContinuousMap.inclusion hUV)).comp
        (sphereThreeOpenHc3H0 U hU).duality.toLinearMap =
      (sphereThreeOpenHc3H0 V hV).duality.toLinearMap.comp
        (integralCompactlySupportedCohomologyPushforward 3 (ContinuousMap.inclusion hUV)
          (_root_.Topology.IsOpenEmbedding.inclusion hUV
            (hU.preimage continuous_subtype_val))) :=
  OpenCapDuality.natural (sphereThreeOpenHc3H0 U hU) (sphereThreeOpenHc3H0 V hV) hUV

/-- Extension to the literal open whole sphere, represented as its univ subtype. -/
def extensionToSphere (U : Set SphereThree) (hU : IsOpen U) :
    integralCompactlySupportedCohomology 3 U →ₗ[ℤ]
      integralCompactlySupportedCohomology 3 (univ : Set SphereThree) :=
  integralCompactlySupportedCohomologyPushforward 3
    (ContinuousMap.inclusion (subset_univ U))
    (_root_.Topology.IsOpenEmbedding.inclusion (subset_univ U)
      (hU.preimage continuous_subtype_val))

/-- Use the kernel's stored module structure consistently with submodule
restriction and the categorical kernel comparison. -/
instance extensionToSphereKernelModule (U : Set SphereThree) (hU : IsOpen U) :
    Module ℤ (LinearMap.ker (extensionToSphere U hU)) :=
  (LinearMap.ker (extensionToSphere U hU)).module

/-- The cap/extension square uses exactly the literal inclusion U → univ. -/
theorem extensionToSphere_cap (U : Set SphereThree) (hU : IsOpen U)
    (a : integralCompactlySupportedCohomology 3 U) :
    integralSingularHomologyMap 0 (ContinuousMap.inclusion (subset_univ U))
        ((sphereThreeOpenHc3H0 U hU).duality a) =
      (sphereThreeOpenHc3H0 univ isOpen_univ).duality (extensionToSphere U hU a) :=
  LinearMap.congr_fun
    (sphereThree_open_Hc3_H0_natural U univ hU isOpen_univ (subset_univ U)) a

/-- Extension vanishes exactly when the actual cap class has zero augmentation. -/
theorem extensionToSphere_eq_zero_iff (U : Set SphereThree) (hU : IsOpen U)
    (a : integralCompactlySupportedCohomology 3 U) :
    extensionToSphere U hU a = 0 ↔
      integralZeroAugmentation ((sphereThreeOpenHc3H0 U hU).duality a) = 0 := by
  letI : PathConnectedSpace (univ : Set SphereThree) :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_univ
  have hk := integralZeroMap_kernel_eq_reduced
    (ContinuousMap.inclusion (subset_univ U))
  have hz :
      integralSingularHomologyMap 0 (ContinuousMap.inclusion (subset_univ U))
          ((sphereThreeOpenHc3H0 U hU).duality a) = 0 ↔
        integralZeroAugmentation ((sphereThreeOpenHc3H0 U hU).duality a) = 0 := by
    change (sphereThreeOpenHc3H0 U hU).duality a ∈
        LinearMap.ker (integralSingularHomologyMap 0
          (ContinuousMap.inclusion (subset_univ U))) ↔
      (sphereThreeOpenHc3H0 U hU).duality a ∈ integralReducedHomologyZero U
    rw [hk]
  calc
    extensionToSphere U hU a = 0 ↔
        (sphereThreeOpenHc3H0 univ isOpen_univ).duality
          (extensionToSphere U hU a) = 0 :=
      (sphereThreeOpenHc3H0 univ isOpen_univ).duality.map_eq_zero_iff.symm
    _ ↔ _ := by rw [← extensionToSphere_cap]; exact hz

/-- The canonical integer augmentation kernel, retaining the actual cap element. -/
def extensionKernelIntegralReducedEquiv (U : Set SphereThree) (hU : IsOpen U) :
    LinearMap.ker (extensionToSphere U hU) ≃ₗ[ℤ] integralReducedHomologyZero U := by
  let e := (sphereThreeOpenHc3H0 U hU).duality
  have he : LinearMap.ker (extensionToSphere U hU) =
      (integralReducedHomologyZero U).comap e.toLinearMap := by
    ext a
    exact extensionToSphere_eq_zero_iff U hU a
  simpa only [extensionToSphereKernelModule, integralReducedHomologyZeroModule] using
    (LinearEquiv.ofEq _ _ he).trans (e.ofSubmodule' (integralReducedHomologyZero U))

@[simp] theorem extensionKernelIntegralReducedEquiv_val
    (U : Set SphereThree) (hU : IsOpen U) (a : LinearMap.ker (extensionToSphere U hU)) :
    (extensionKernelIntegralReducedEquiv U hU a).val =
      (sphereThreeOpenHc3H0 U hU).duality a.val := rfl

/-! The genuine integer coefficient and augmentation bridge. -/

/-- Mathlib's integer H0 augmentation, with the project's genuine integer source. -/
abbrev integerAugmentation (X : Type) [TopologicalSpace X] :
    IntegerHomology.homology (TopCat.of X) 0 ⟶ ModuleCat.of ℤ ℤ :=
  (TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ)

instance integerAugmentationKernelModule (X : Type) [TopologicalSpace X] :
    Module ℤ (LinearMap.ker (integerAugmentation X).hom) :=
  (LinearMap.ker (integerAugmentation X).hom).module

@[reassoc] theorem integerAugmentation_natural
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    IntegerHomology.homologyMap (TopCat.ofHom f) 0 ≫ integerAugmentation Y =
      integerAugmentation X :=
  R148QZReducedH0.singular_augmentation_naturality (ModuleCat.of ℤ ℤ) (TopCat.ofHom f)

/-- The actual coefficient comparison takes precisely the canonical reduced
classes to Mathlib's reduced classes. The proof factors both augmentations
through their actual maps to PUnit and uses the point augmentation isomorphism. -/
theorem integerCoefficient_augmentation_zero_iff
    (X : Type) [TopologicalSpace X] (a : integralSingularHomology 0 X) :
    integralZeroAugmentation a = 0 ↔
      integerAugmentation X ((integerCoefficientIso 0 X).hom a) = 0 := by
  let p : C(X, PUnit) := ContinuousMap.const X PUnit.unit
  let ep := moduleCatIsoLinearEquiv (integerCoefficientIso 0 PUnit)
  let eq := (asIso (integerAugmentation PUnit)).toLinearEquiv
  have hn := integerCoefficientIso_naturality 0 p a
  have ha := ConcreteCategory.congr_hom (integerAugmentation_natural p)
    ((integerCoefficientIso 0 X).hom a)
  change integerAugmentation PUnit
      (IntegerHomology.homologyMap (TopCat.ofHom p) 0
        ((integerCoefficientIso 0 X).hom a)) =
    integerAugmentation X ((integerCoefficientIso 0 X).hom a) at ha
  calc
    integralZeroAugmentation a = 0 ↔ integralSingularHomologyMap 0 p a = 0 :=
      integralPointZeroEquiv.map_eq_zero_iff
    _ ↔ ep (integralSingularHomologyMap 0 p a) = 0 := ep.map_eq_zero_iff.symm
    _ ↔ IntegerHomology.homologyMap (TopCat.ofHom p) 0
        ((integerCoefficientIso 0 X).hom a) = 0 := by
      change (integerCoefficientIso 0 PUnit).hom (integralSingularHomologyMap 0 p a) = 0 ↔ _
      rw [hn]
    _ ↔ integerAugmentation PUnit
        (IntegerHomology.homologyMap (TopCat.ofHom p) 0
          ((integerCoefficientIso 0 X).hom a)) = 0 := eq.map_eq_zero_iff.symm
    _ ↔ _ := by rw [ha]

/-- Restriction of the specific natural coefficient comparison to the two
actual augmentation kernels. -/
def integralReducedIntegerKernelEquiv (X : Type) [TopologicalSpace X] :
    integralReducedHomologyZero X ≃ₗ[ℤ] LinearMap.ker (integerAugmentation X).hom := by
  let e := moduleCatIsoLinearEquiv (integerCoefficientIso 0 X)
  have he : integralReducedHomologyZero X =
      (LinearMap.ker (integerAugmentation X).hom).comap e.toLinearMap := by
    ext a
    exact integerCoefficient_augmentation_zero_iff X a
  simpa only [integralReducedHomologyZeroModule, integerAugmentationKernelModule] using
    (LinearEquiv.ofEq _ _ he).trans
      (e.ofSubmodule' (LinearMap.ker (integerAugmentation X).hom))

@[simp] theorem integralReducedIntegerKernelEquiv_val
    (X : Type) [TopologicalSpace X] (a : integralReducedHomologyZero X) :
    (integralReducedIntegerKernelEquiv X a).val = (integerCoefficientIso 0 X).hom a.val := rfl

/-- The target is exactly SphereSeparation's actual integer reduced H0,
so its integer component-count theorem applies without a coefficient change. -/
def integralReducedMathlibIso (X : Type) [TopologicalSpace X] :
    ModuleCat.of ℤ (integralReducedHomologyZero X) ≅
      SphereSeparation.reducedSingularH0 (TopCat.of X) :=
  (integralReducedIntegerKernelEquiv X).toModuleIso ≪≫
    (ModuleCat.kernelIsoKer (integerAugmentation X)).symm

/-- The comparison's underlying H0 arrow is the actual coefficient arrow. -/
theorem integralReducedMathlibIso_hom_ι_apply
    (X : Type) [TopologicalSpace X] (a : integralReducedHomologyZero X) :
    kernel.ι (integerAugmentation X) ((integralReducedMathlibIso X).hom a) =
      (integerCoefficientIso 0 X).hom a.val := by
  change ((ModuleCat.kernelIsoKer (integerAugmentation X)).inv ≫
    kernel.ι (integerAugmentation X)) (integralReducedIntegerKernelEquiv X a) = _
  rw [ModuleCat.kernelIsoKer_inv_kernel_ι]
  rfl

/-- Actual top-degree extension kernel is the genuine integer reduced H0. -/
def sphereThreeExtensionKernelReducedIso (U : Set SphereThree) (hU : IsOpen U) :
    ModuleCat.of ℤ (LinearMap.ker (extensionToSphere U hU)) ≅
      SphereSeparation.reducedSingularH0 (TopCat.of U) :=
  (extensionKernelIntegralReducedEquiv U hU).toModuleIso ≪≫ integralReducedMathlibIso U

/-- The final kernel isomorphism retains the cap class and then applies the
explicit coefficient comparison. This specifies its relation to actual H0. -/
theorem sphereThreeExtensionKernelReducedIso_hom_ι_apply
    (U : Set SphereThree) (hU : IsOpen U) (a : LinearMap.ker (extensionToSphere U hU)) :
    kernel.ι (integerAugmentation U)
        ((sphereThreeExtensionKernelReducedIso U hU).hom a) =
      (integerCoefficientIso 0 U).hom ((sphereThreeOpenHc3H0 U hU).duality a.val) := by
  exact integralReducedMathlibIso_hom_ι_apply U
    (extensionKernelIntegralReducedEquiv U hU a)

end RauzyN4.R148IntegerTopCapKernel

import RauzyN4.R148QZCapBasis
import RauzyN4.R148QZSphereCapNaturality

/-!
Actual Q/Z top-degree cap duality on open subsets of S³, and injectivity
of extension from a path-connected open subset.

The orientation input remains the actual compatible integer family.
The cap square uses actual nested extension and singular H0 inclusion.
Injectivity of H0 inclusion follows from the actual augmentation square
and the augmentation isomorphism of the source. No End(Q/Z)-module
structure on H0 and no compactum Alexander premise is needed.
-/

noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace RauzyN4.R148QZTopCapConnected

open R148QZCompactSupport R148QZCompactSupportCap R148QZCompactSupportOpenNaturality
open R148QZSphereCapNaturality R148QZCapBasis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The actual degree-(3,0) cap map, with the already fixed integer orientation family. -/
def sphereOpenTopCap (U : Set SphereThree) (hU : IsOpen U) :
    CompactCohomology (TopCat.of U) 3 →ₗ[ℤ]
      R148QZReducedH0.homology (TopCat.of U) 0 :=
  compactSupportCap (TopCat.of U) 3 0 (sphereOpenIntegerFamily U hU)

/-- Actual global Q/Z cap duality in top degree on each actual sphere open set. -/
theorem sphereOpenTopCap_bijective (U : Set SphereThree) (hU : IsOpen U) :
    Function.Bijective (sphereOpenTopCap U hU) := by
  apply capProperty_charted_open (E := EuclideanSpace ℝ (Fin 3)) (by simp) U hU
    3 0 (by simp) (sphereOpenIntegerFamily U hU)
  intro p
  exact integerFamilyOfVendor_localGenerator (TopCat.of U) 3
    (Classical.choose (R148AmbientOrientation.sphereThree_open_compactOrientation U hU)) p

def sphereOpenTopCapEquiv (U : Set SphereThree) (hU : IsOpen U) :
    CompactCohomology (TopCat.of U) 3 ≃ₗ[ℤ]
      R148QZReducedH0.homology (TopCat.of U) 0 :=
  LinearEquiv.ofBijective (sphereOpenTopCap U hU) (sphereOpenTopCap_bijective U hU)

/-- Naturality uses the actual inclusion and the original compact-support extension. -/
theorem sphereOpenTopCap_natural_apply
    (U V : Set SphereThree) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (a : CompactCohomology (TopCat.of U) 3) :
    R148QZReducedH0.homologyMap (TopCat.ofHom (ContinuousMap.inclusion hUV)) 0
        (sphereOpenTopCap U hU a) =
      sphereOpenTopCap V hV
        (extensionBetween (TopCat.of SphereThree) hU hV hUV 3 a) := by
  exact compactSupportCap_extensionBetween_apply (TopCat.of SphereThree) hU hV hUV 3 0
    (sphereOpenIntegerFamily U hU) (sphereOpenIntegerFamily V hV)
    (sphereOpenIntegerFamily_natural U V hU hV hUV) a

theorem sphereOpenTopCap_natural
    (U V : Set SphereThree) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    (R148QZReducedH0.homologyMap (TopCat.ofHom (ContinuousMap.inclusion hUV)) 0).hom.comp
        (sphereOpenTopCap U hU) =
      (sphereOpenTopCap V hV).comp
        (extensionBetweenInt (TopCat.of SphereThree) hU hV hUV 3) := by
  ext a
  exact sphereOpenTopCap_natural_apply U V hU hV hUV a

/-- For any actual continuous map from a path-connected space, the Q/Z H0
map is injective. Only the source augmentation needs to be invertible. -/
theorem qzHomologyZeroMap_injective_of_pathConnected
    {X Y : TopCat.{0}} [PathConnectedSpace X] (f : X ⟶ Y) :
    Function.Injective (R148QZReducedH0.homologyMap f 0) := by
  have hi : Function.Injective (R148QZReducedH0.pointAugmentation X) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  intro a b hab
  apply hi
  have ha := ConcreteCategory.congr_hom (R148QZReducedH0.pointAugmentation_naturality f) a
  have hb := ConcreteCategory.congr_hom (R148QZReducedH0.pointAugmentation_naturality f) b
  change R148QZReducedH0.pointAugmentation Y (R148QZReducedH0.homologyMap f 0 a) =
    R148QZReducedH0.pointAugmentation X a at ha
  change R148QZReducedH0.pointAugmentation Y (R148QZReducedH0.homologyMap f 0 b) =
    R148QZReducedH0.pointAugmentation X b at hb
  exact ha.symm.trans ((congrArg (R148QZReducedH0.pointAugmentation Y) hab).trans hb)

/-- Top-degree extension is injective whenever its source open set is
path connected. No connectivity assumption on the target open set is used. -/
theorem extensionBetweenInt_top_injective_of_pathConnected
    (U V : Set SphereThree) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    [PathConnectedSpace U] :
    Function.Injective (extensionBetweenInt (TopCat.of SphereThree) hU hV hUV 3) := by
  intro a b hab
  apply (sphereOpenTopCap_bijective U hU).injective
  apply qzHomologyZeroMap_injective_of_pathConnected
    (TopCat.ofHom (ContinuousMap.inclusion hUV))
  rw [sphereOpenTopCap_natural_apply, sphereOpenTopCap_natural_apply]
  exact congrArg (sphereOpenTopCap V hV) hab

/-- The literal extension to the whole sphere is injective for a connected
open complement, retaining the exact map used by the support colimit. -/
theorem extensionToWhole_top_injective_of_pathConnected
    (U : Set SphereThree) (hU : IsOpen U) [PathConnectedSpace U] :
    Function.Injective
      (extensionBetweenInt (TopCat.of SphereThree) hU isOpen_univ (subset_univ U) 3) :=
  extensionBetweenInt_top_injective_of_pathConnected U univ hU isOpen_univ (subset_univ U)

open R148QZCompactSupportOpen R148AmbientOrientation R148AmbientCapNaturality

/-- The actual ambient extension by zero is injective as well. Both
integer orientation families come from the same actual sphere class;
their compatibility is proved before applying the cap square. -/
theorem extensionByZeroInt_top_injective_of_pathConnected
    (U : Set SphereThree) (hU : IsOpen U) [PathConnectedSpace U] :
    Function.Injective (extensionByZeroInt (TopCat.of SphereThree) U hU 3) := by
  obtain ⟨oSphere, hSphere⟩ := exists_compactOrientation_restriction 3
    (ContinuousMap.id SphereThree) _root_.Topology.IsOpenEmbedding.id sphereThreeOrientation
  let oU := Classical.choose (sphereThree_open_compactOrientation U hU)
  have hcVendor : ∀ K : Compacts U,
      integralRelativeHomologyMap 3 (singularSubspaceInclusion U)
        (mapsTo_iff_image_subset.mpr (image_compl_subset Subtype.val_injective))
        (oU.classAt K) =
      oSphere.classAt (K.map (singularSubspaceInclusion U)
        (singularSubspaceInclusion U).continuous) := by
    apply compactOrientation_map_of_common_absolute 3
      (singularSubspaceInclusion U) Subtype.val_injective
      (ContinuousMap.id SphereThree) _root_.Topology.IsOpenEmbedding.id
      sphereThreeOrientation oU oSphere
    · intro K
      change integralRelativeHomologyMap 3 (singularSubspaceInclusion U)
        (mapsTo_iff_image_subset.mpr
          (image_compl_subset hU.isOpenEmbedding_subtypeVal.injective))
        ((Classical.choose (sphereThree_open_compactOrientation U hU)).classAt K) =
        integralAbsoluteToRelative 3
          (K.map (singularSubspaceInclusion U)
            (singularSubspaceInclusion U).continuous : Set SphereThree)ᶜ
          sphereThreeOrientation.fundamentalClass
      exact Classical.choose_spec (sphereThree_open_compactOrientation U hU) K
    · exact hSphere
  let cSphere := integerFamilyOfVendor (TopCat.of SphereThree) 3 oSphere
  have hc : ∀ K : Compacts U,
      IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion (TopCat.of SphereThree) U)
        (supportInclusion_mapsTo (TopCat.of SphereThree) U K) 3
        ((sphereOpenIntegerFamily U hU).classAt K) =
      cSphere.classAt (supportInAmbient (TopCat.of SphereThree) U K) := by
    intro K
    exact integerFamilyOfVendor_map (TopCat.of U) 3
      (IntegerHomology.inclusion (TopCat.of SphereThree) U) Subtype.val_injective
      oU oSphere hcVendor K
  have hcap := compactSupportCap_extensionByZero (TopCat.of SphereThree) U hU 3 0
    (sphereOpenIntegerFamily U hU) cSphere hc
  intro a b hab
  apply (sphereOpenTopCap_bijective U hU).injective
  apply qzHomologyZeroMap_injective_of_pathConnected
    (IntegerHomology.inclusion (TopCat.of SphereThree) U)
  exact (LinearMap.congr_fun hcap a).trans
    ((congrArg (compactSupportCap (TopCat.of SphereThree) 3 0 cSphere) hab).trans
      (LinearMap.congr_fun hcap b).symm)

end RauzyN4.R148QZTopCapConnected

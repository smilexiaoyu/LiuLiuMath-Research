import RauzyN4.R148QZCompactSupportCap
import RauzyN4.R148QZCompactSupportOpenNaturality
import RauzyN4.R148AmbientCapNaturality

/-!
The actual Q/Z compact-support cap square for nested open subsets of S³.

The chosen integral compact orientations both transport to the same fixed
sphere fundamental class. Their compatibility is therefore a theorem, not
an extra coherence hypothesis. Actual relative cap naturality and inverse
excision give the support square, which descends through the original
compact-support colimit. No global Q/Z duality assertion is used.
-/

noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace RauzyN4.R148QZSphereCapNaturality

open R148QZRelativeCohomology R148QZRelativeCapHomology
open R148QZCompactSupport R148QZCompactSupportOpen
open R148QZCompactSupportOpenNaturality R148QZCompactSupportCap
open R148AmbientOrientation R148AmbientCapNaturality

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

section NestedOpenCap

variable (X : TopCat.{0}) [T2Space X]

/-- The existing extension between actual open subsets, viewed only as
integer-linear for composition with the actual Q/Z cap map. -/
def extensionBetweenInt {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (n : ℕ) :
    CompactCohomology (TopCat.of U) n →ₗ[ℤ] CompactCohomology (TopCat.of V) n where
  toFun := extensionBetween X hU hV hUV n
  map_add' := (extensionBetween X hU hV hUV n).map_add
  map_smul' z a := by
    simpa only [Int.cast_id, RingHom.id_apply] using!
      map_intCast_smul (extensionBetween X hU hV hUV n).toAddMonoidHom ℤ ℤ z a

@[simp] theorem extensionBetweenInt_apply {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (n : ℕ)
    (a : CompactCohomology (TopCat.of U) n) :
    extensionBetweenInt X hU hV hUV n a = extensionBetween X hU hV hUV n a := rfl

/-- The actual pair map and inverse nested restriction give the cap square
at each original compact support. -/
theorem compactSupportCap_nestedAtSupport {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (k m : ℕ)
    (cU : CompatibleIntegerFamily (TopCat.of U) (k + m))
    (cV : CompatibleIntegerFamily (TopCat.of V) (k + m))
    (hc : ∀ K : Compacts U,
      IntegerHomology.relativeHomologyMap (IntegerHomology.setInclusion hUV)
          (nested_mapsTo X hUV K (targetSupport X hUV K) (targetSupport_same X hUV K))
          (k + m) (cU.classAt K) = cV.classAt (targetSupport X hUV K))
    (K : Compacts U) (a : supportFamily (TopCat.of U) k K) :
    R148QZReducedH0.homologyMap (IntegerHomology.setInclusion hUV) m
        (qzActualRelativeCohomologyCapToAbsolute (K : Set U)ᶜ k m a (cU.classAt K)) =
      qzActualRelativeCohomologyCapToAbsolute (targetSupport X hUV K : Set V)ᶜ k m
        (extendSupport X hU hV hUV K (targetSupport X hUV K)
          (targetSupport_same X hUV K) k a)
        (cV.classAt (targetSupport X hUV K)) := by
  have hcancel := congrArg
    (fun g : supportModule (TopCat.of U) k K ⟶ supportModule (TopCat.of U) k K => g a)
    (nestedRestrictionIso X hU hV hUV K (targetSupport X hUV K)
      (targetSupport_same X hUV K) k).inv_hom_id
  change (nestedRestrictionIso X hU hV hUV K (targetSupport X hUV K)
      (targetSupport_same X hUV K) k).hom
      (extendSupport X hU hV hUV K (targetSupport X hUV K)
        (targetSupport_same X hUV K) k a) = a at hcancel
  rw [nestedRestrictionIso_hom X hU hV hUV K (targetSupport X hUV K)
    (targetSupport_same X hUV K) k] at hcancel
  have h := qzActualRelativeCohomologyCapToAbsolute_natural k m
    (ContinuousMap.inclusion hUV)
    (nested_mapsTo X hUV K (targetSupport X hUV K) (targetSupport_same X hUV K))
    (extendSupport X hU hV hUV K (targetSupport X hUV K)
      (targetSupport_same X hUV K) k a) (cU.classAt K)
  change R148QZReducedH0.homologyMap (IntegerHomology.setInclusion hUV) m
      (qzActualRelativeCohomologyCapToAbsolute (K : Set U)ᶜ k m
        (nestedRestriction X hUV K (targetSupport X hUV K) (targetSupport_same X hUV K) k
          (extendSupport X hU hV hUV K (targetSupport X hUV K)
            (targetSupport_same X hUV K) k a)) (cU.classAt K)) =
    qzActualRelativeCohomologyCapToAbsolute (targetSupport X hUV K : Set V)ᶜ k m
      (extendSupport X hU hV hUV K (targetSupport X hUV K)
        (targetSupport_same X hUV K) k a)
      (IntegerHomology.relativeHomologyMap (IntegerHomology.setInclusion hUV)
        (nested_mapsTo X hUV K (targetSupport X hUV K) (targetSupport_same X hUV K))
        (k + m) (cU.classAt K)) at h
  rw [hcancel, hc K] at h
  exact h

/-- Every class has an original compact-support representative, so the
support square gives the same square on the actual colimits. -/
theorem compactSupportCap_extensionBetween_apply {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (k m : ℕ)
    (cU : CompatibleIntegerFamily (TopCat.of U) (k + m))
    (cV : CompatibleIntegerFamily (TopCat.of V) (k + m))
    (hc : ∀ K : Compacts U,
      IntegerHomology.relativeHomologyMap (IntegerHomology.setInclusion hUV)
          (nested_mapsTo X hUV K (targetSupport X hUV K) (targetSupport_same X hUV K))
          (k + m) (cU.classAt K) = cV.classAt (targetSupport X hUV K))
    (a : CompactCohomology (TopCat.of U) k) :
    R148QZReducedH0.homologyMap (IntegerHomology.setInclusion hUV) m
        (compactSupportCap (TopCat.of U) k m cU a) =
      compactSupportCap (TopCat.of V) k m cV (extensionBetween X hU hV hUV k a) := by
  obtain ⟨K, a, rfl⟩ := exists_support_representative (TopCat.of U) k a
  rw [compactSupportCap_ofSupport (TopCat.of U) k m cU K a,
    extensionBetween_ofSupport X hU hV hUV k K a,
    compactSupportCap_ofSupport]
  exact compactSupportCap_nestedAtSupport X hU hV hUV k m cU cV hc K a

end NestedOpenCap

/-! Coherence of the actual sphere family comes from its fixed ambient
integer fundamental class, independently of any Q/Z cap isomorphism. -/

theorem sphereOpenVendorOrientation_natural
    (U V : Set SphereThree) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    ∀ K : Compacts U,
      integralRelativeHomologyMap 3 (ContinuousMap.inclusion hUV)
          (mapsTo_iff_image_subset.mpr (image_compl_subset (Set.inclusion_injective hUV)))
          ((Classical.choose (sphereThree_open_compactOrientation U hU)).classAt K) =
        (Classical.choose (sphereThree_open_compactOrientation V hV)).classAt
          (targetSupport (TopCat.of SphereThree) hUV K) := by
  exact compactOrientation_map_of_common_absolute 3
    (ContinuousMap.inclusion hUV) (Set.inclusion_injective hUV)
    (singularSubspaceInclusion V) hV.isOpenEmbedding_subtypeVal sphereThreeOrientation
    (Classical.choose (sphereThree_open_compactOrientation U hU))
    (Classical.choose (sphereThree_open_compactOrientation V hV))
    (Classical.choose_spec (sphereThree_open_compactOrientation U hU))
    (Classical.choose_spec (sphereThree_open_compactOrientation V hV))

/-- The chosen actual integer families commute with the literal nested
inclusion. There is no additional orientation-coherence input. -/
theorem sphereOpenIntegerFamily_natural
    (U V : Set SphereThree) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (K : Compacts U) :
    IntegerHomology.relativeHomologyMap (IntegerHomology.setInclusion hUV)
        (nested_mapsTo (TopCat.of SphereThree) hUV K
          (targetSupport (TopCat.of SphereThree) hUV K)
          (targetSupport_same (TopCat.of SphereThree) hUV K)) 3
        ((sphereOpenIntegerFamily U hU).classAt K) =
      (sphereOpenIntegerFamily V hV).classAt (targetSupport (TopCat.of SphereThree) hUV K) := by
  exact integerFamilyOfVendor_map (TopCat.of U) 3 (IntegerHomology.setInclusion hUV)
    (Set.inclusion_injective hUV)
    (Classical.choose (sphereThree_open_compactOrientation U hU))
    (Classical.choose (sphereThree_open_compactOrientation V hV))
    (sphereOpenVendorOrientation_natural U V hU hV hUV) K

/-- The actual degree-(2,1) sphere cap map commutes with homology of the
original inclusion and extension by zero on actual compact-support classes. -/
theorem sphereOpenCap_natural_apply
    (U V : Set SphereThree) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (a : CompactCohomology (TopCat.of U) 2) :
    R148QZReducedH0.homologyMap (TopCat.ofHom (ContinuousMap.inclusion hUV)) 1
        (sphereOpenCap U hU a) =
      sphereOpenCap V hV (extensionBetween (TopCat.of SphereThree) hU hV hUV 2 a) := by
  exact compactSupportCap_extensionBetween_apply (TopCat.of SphereThree) hU hV hUV 2 1
    (sphereOpenIntegerFamily U hU) (sphereOpenIntegerFamily V hV)
    (sphereOpenIntegerFamily_natural U V hU hV hUV) a

/-- The same square as an equality of integer-linear maps, with the
extension map retaining its exact previously constructed underlying map. -/
theorem sphereOpenCap_natural
    (U V : Set SphereThree) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    (R148QZReducedH0.homologyMap (TopCat.ofHom (ContinuousMap.inclusion hUV)) 1).hom.comp
        (sphereOpenCap U hU) =
      (sphereOpenCap V hV).comp
        (extensionBetweenInt (TopCat.of SphereThree) hU hV hUV 2) := by
  ext a
  exact sphereOpenCap_natural_apply U V hU hV hUV a

end RauzyN4.R148QZSphereCapNaturality

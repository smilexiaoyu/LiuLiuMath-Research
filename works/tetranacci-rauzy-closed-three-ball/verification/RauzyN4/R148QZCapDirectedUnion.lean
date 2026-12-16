import RauzyN4.R148QZCompactSupportDirected
import RauzyN4.R148QZHomologyDirectedUnion
import RauzyN4.R148QZSphereCapNaturality

/-! Directed-open gluing for the actual Q/Z compact-support cap.

The source and target are the existing actual cohomology and homology
objects. Their finite-support representative theorems and the target's
eventual-zero theorem prove that a compatible actual map is bijective on
the union when it is bijective on every member. The sphere specialization
constructs orientation coherence from one fixed ambient fundamental class.
-/

noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace RauzyN4.R148QZCapDirectedUnion

open R148QZRelativeCohomology R148QZCompactSupport R148QZCompactSupportOpen
open R148QZCompactSupportOpenNaturality R148QZCompactSupportCap
open R148QZSphereCapNaturality R148AmbientOrientation R148AmbientCapNaturality

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

section ActualMaps

variable (X : TopCat.{0}) [T2Space X]
variable {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
variable (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hmono : Monotone U)
variable (hcover : (⋃ i, U i) = Set.univ)

include hU hcover

/-- Bijections glue for actual maps, using actual extension by zero on the
source and actual inclusion on Q/Z singular homology. -/
theorem naturalMap_bijective_of_directedCover (k m : ℕ)
    (F : CompactCohomology X k →ₗ[ℤ] R148QZReducedH0.homology X m)
    (Fi : ∀ i, CompactCohomology (TopCat.of (U i)) k →ₗ[ℤ]
      R148QZReducedH0.homology (TopCat.of (U i)) m)
    (hambient : ∀ i a,
      R148QZReducedH0.homologyMap (IntegerHomology.inclusion X (U i)) m (Fi i a) =
        F (extensionByZero X (U i) (hU i) k a))
    (hnested : ∀ i j (hij : i ≤ j) a,
      R148QZReducedH0.homologyMap (IntegerHomology.setInclusion (hmono hij)) m (Fi i a) =
        Fi j (extensionBetween X (hU i) (hU j) (hmono hij) k a))
    (hbij : ∀ i, Function.Bijective (Fi i)) : Function.Bijective F := by
  have hzero (z : CompactCohomology X k) (hz : F z = 0) : z = 0 := by
    obtain ⟨i, a, rfl⟩ :=
      R148QZCompactSupportDirected.exists_open_representative X U hU hmono hcover k z
    have ha : R148QZReducedH0.homologyMap (IntegerHomology.inclusion X (U i)) m (Fi i a) = 0 :=
      (hambient i a).trans hz
    obtain ⟨j, hij, hj⟩ :=
      R148QZHomologyDirectedUnion.inclusion_eventual_zero X U hU hmono hcover m i (Fi i a) ha
    have hFj : Fi j (extensionBetween X (hU i) (hU j) (hmono hij) k a) = 0 :=
      (hnested i j hij a).symm.trans hj
    have hext : extensionBetween X (hU i) (hU j) (hmono hij) k a = 0 :=
      (hbij j).injective (hFj.trans (map_zero (Fi j)).symm)
    have h := LinearMap.congr_fun
      (extensionByZero_nested X (hU i) (hU j) (hmono hij) k) a
    change extensionByZero X (U j) (hU j) k
      (extensionBetween X (hU i) (hU j) (hmono hij) k a) =
        extensionByZero X (U i) (hU i) k a at h
    rw [hext, map_zero] at h
    exact h.symm
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hab, sub_self]
  · intro z
    obtain ⟨i, a, ha⟩ :=
      R148QZHomologyDirectedUnion.exists_open_representative X U hU hmono hcover m z
    obtain ⟨b, hb⟩ := (hbij i).surjective a
    refine ⟨extensionByZero X (U i) (hU i) k b, ?_⟩
    rw [← hambient i b, hb, ha]

/-- The preceding gluing theorem for the genuine supported relative cap
map. The compatibility inputs concern actual integral orientation classes. -/
theorem compactSupportCap_bijective_of_directedCover (k m : ℕ)
    (c : CompatibleIntegerFamily X (k + m))
    (ci : ∀ i, CompatibleIntegerFamily (TopCat.of (U i)) (k + m))
    (hc : ∀ i (K : Compacts (U i)),
      IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion X (U i))
          (supportInclusion_mapsTo X (U i) K) (k + m) ((ci i).classAt K) =
        c.classAt (supportInAmbient X (U i) K))
    (hci : ∀ i j (hij : i ≤ j) (K : Compacts (U i)),
      IntegerHomology.relativeHomologyMap (IntegerHomology.setInclusion (hmono hij))
          (nested_mapsTo X (hmono hij) K (targetSupport X (hmono hij) K)
            (targetSupport_same X (hmono hij) K)) (k + m) ((ci i).classAt K) =
        (ci j).classAt (targetSupport X (hmono hij) K))
    (hbij : ∀ i, Function.Bijective (compactSupportCap (TopCat.of (U i)) k m (ci i))) :
    Function.Bijective (compactSupportCap X k m c) := by
  apply naturalMap_bijective_of_directedCover X U hU hmono hcover k m
    (compactSupportCap X k m c) (fun i => compactSupportCap (TopCat.of (U i)) k m (ci i))
  · intro i a
    exact LinearMap.congr_fun
      (compactSupportCap_extensionByZero X (U i) (hU i) k m (ci i) c (hc i)) a
  · intro i j hij a
    exact compactSupportCap_extensionBetween_apply X (hU i) (hU j) (hmono hij) k m
      (ci i) (ci j) (hci i j hij) a
  · exact hbij

end ActualMaps

section SphereSubspaces

/-- The literal map from an open subset of an open sphere subset to S³. -/
def sphereSubspaceInclusion (V : Set SphereThree) (U : Set V) : C(U, SphereThree) :=
  (singularSubspaceInclusion V).comp (singularSubspaceInclusion U)

theorem sphereSubspaceInclusion_isOpenEmbedding
    (V : Set SphereThree) (hV : IsOpen V) (U : Set V) (hU : IsOpen U) :
    IsOpenEmbedding (sphereSubspaceInclusion V U) :=
  hV.isOpenEmbedding_subtypeVal.comp hU.isOpenEmbedding_subtypeVal

/-- Restrict the same accepted sphere fundamental class to the actual
twice-subtyped open space, without choosing an unrelated orientation. -/
def sphereSubspaceVendorOrientation
    (V : Set SphereThree) (hV : IsOpen V) (U : Set V) (hU : IsOpen U) :
    CompactOrientation 3 U :=
  Classical.choose (exists_compactOrientation_restriction 3 (sphereSubspaceInclusion V U)
    (sphereSubspaceInclusion_isOpenEmbedding V hV U hU) sphereThreeOrientation)

theorem sphereSubspaceVendorOrientation_transport
    (V : Set SphereThree) (hV : IsOpen V) (U : Set V) (hU : IsOpen U)
    (K : Compacts U) :
    integralRelativeHomologyMap 3 (sphereSubspaceInclusion V U)
        (mapsTo_iff_image_subset.mpr
          (image_compl_subset (sphereSubspaceInclusion_isOpenEmbedding V hV U hU).injective))
        ((sphereSubspaceVendorOrientation V hV U hU).classAt K) =
      integralAbsoluteToRelative 3
        (K.map (sphereSubspaceInclusion V U) (sphereSubspaceInclusion V U).continuous :
          Set SphereThree)ᶜ sphereThreeOrientation.fundamentalClass :=
  Classical.choose_spec (exists_compactOrientation_restriction 3 (sphereSubspaceInclusion V U)
    (sphereSubspaceInclusion_isOpenEmbedding V hV U hU) sphereThreeOrientation) K

def sphereSubspaceIntegerFamily
    (V : Set SphereThree) (hV : IsOpen V) (U : Set V) (hU : IsOpen U) :
    CompatibleIntegerFamily (TopCat.of U) 3 :=
  integerFamilyOfVendor (TopCat.of U) 3 (sphereSubspaceVendorOrientation V hV U hU)

def sphereSubspaceCap
    (V : Set SphereThree) (hV : IsOpen V) (U : Set V) (hU : IsOpen U) :
    CompactCohomology (TopCat.of U) 2 →ₗ[ℤ] R148QZReducedH0.homology (TopCat.of U) 1 :=
  compactSupportCap (TopCat.of U) 2 1 (sphereSubspaceIntegerFamily V hV U hU)

/-- Actual integral coherence with the chosen orientation on V. -/
theorem sphereSubspaceIntegerFamily_toAmbient
    (V : Set SphereThree) (hV : IsOpen V) (U : Set V) (hU : IsOpen U)
    (K : Compacts U) :
    IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion (TopCat.of V) U)
        (supportInclusion_mapsTo (TopCat.of V) U K) 3
        ((sphereSubspaceIntegerFamily V hV U hU).classAt K) =
      (sphereOpenIntegerFamily V hV).classAt (supportInAmbient (TopCat.of V) U K) := by
  apply integerFamilyOfVendor_map (TopCat.of U) 3
    (IntegerHomology.inclusion (TopCat.of V) U) Subtype.val_injective
    (sphereSubspaceVendorOrientation V hV U hU)
    (Classical.choose (sphereThree_open_compactOrientation V hV))
  exact compactOrientation_map_of_common_absolute 3 (singularSubspaceInclusion U)
    Subtype.val_injective (singularSubspaceInclusion V) hV.isOpenEmbedding_subtypeVal
    sphereThreeOrientation (sphereSubspaceVendorOrientation V hV U hU)
    (Classical.choose (sphereThree_open_compactOrientation V hV))
    (sphereSubspaceVendorOrientation_transport V hV U hU)
    (Classical.choose_spec (sphereThree_open_compactOrientation V hV))

/-- Actual integral coherence for nested members of the subspace cover. -/
theorem sphereSubspaceIntegerFamily_natural
    (V : Set SphereThree) (hV : IsOpen V) (U W : Set V)
    (hU : IsOpen U) (hW : IsOpen W) (hUW : U ⊆ W) (K : Compacts U) :
    IntegerHomology.relativeHomologyMap (IntegerHomology.setInclusion hUW)
        (nested_mapsTo (TopCat.of V) hUW K (targetSupport (TopCat.of V) hUW K)
          (targetSupport_same (TopCat.of V) hUW K)) 3
        ((sphereSubspaceIntegerFamily V hV U hU).classAt K) =
      (sphereSubspaceIntegerFamily V hV W hW).classAt (targetSupport (TopCat.of V) hUW K) := by
  apply integerFamilyOfVendor_map (TopCat.of U) 3 (IntegerHomology.setInclusion hUW)
    (Set.inclusion_injective hUW) (sphereSubspaceVendorOrientation V hV U hU)
    (sphereSubspaceVendorOrientation V hV W hW)
  exact compactOrientation_map_of_common_absolute 3 (ContinuousMap.inclusion hUW)
    (Set.inclusion_injective hUW) (sphereSubspaceInclusion V W)
    (sphereSubspaceInclusion_isOpenEmbedding V hV W hW) sphereThreeOrientation
    (sphereSubspaceVendorOrientation V hV U hU) (sphereSubspaceVendorOrientation V hV W hW)
    (sphereSubspaceVendorOrientation_transport V hV U hU)
    (sphereSubspaceVendorOrientation_transport V hV W hW)

/-- The genuine accepted sphere cap is bijective on a directed open union
once the genuine caps on its members are bijective. No global isomorphism
or orientation-coherence hypothesis is added. -/
theorem sphereOpenCap_bijective_of_directedCover
    (V : Set SphereThree) (hV : IsOpen V)
    {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (U : ι → Set V) (hU : ∀ i, IsOpen (U i)) (hmono : Monotone U)
    (hcover : (⋃ i, U i) = Set.univ)
    (hbij : ∀ i, Function.Bijective (sphereSubspaceCap V hV (U i) (hU i))) :
    Function.Bijective (sphereOpenCap V hV) := by
  exact compactSupportCap_bijective_of_directedCover (TopCat.of V) U hU hmono hcover 2 1
    (sphereOpenIntegerFamily V hV) (fun i => sphereSubspaceIntegerFamily V hV (U i) (hU i))
    (fun i => sphereSubspaceIntegerFamily_toAmbient V hV (U i) (hU i))
    (fun i j hij => sphereSubspaceIntegerFamily_natural V hV (U i) (U j)
      (hU i) (hU j) (hmono hij)) hbij

end SphereSubspaces

end RauzyN4.R148QZCapDirectedUnion

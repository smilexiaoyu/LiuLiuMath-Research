import RauzyN4.R148AmbientOrientation
import DifferentialGeometry.Topology.Homology.CompactHomologyFamilyNaturality
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CompactlySupportedCohomology.CapNaturality

/-!
Cap duality on open subsets, all oriented by one ambient absolute class.

The compatibility of the compact orientation classes is proved from their
transport equations.  The proof uses the actual relative homology map for
the common ambient open embedding, its injectivity by open excision, and
the composition law for actual relative homology maps.  No compatibility
or duality condition on a removed compactum is an input.

The resulting square uses actual singular homology inclusion and the
vendor's compact-support pushforward (extension by zero).  These are
integer statements; no coefficient change or Alexander comparison is
asserted here.
-/
noncomputable section
open Set TopologicalSpace
open scoped Manifold
open DifferentialGeometry.Topology
open RauzyN4.R148AmbientOrientation
namespace RauzyN4.R148AmbientCapNaturality
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- Two compact orientation families with the same ambient absolute
transport automatically agree across the intermediate embedding.

`integralRelativeHomology_family_map_of_comp` proves this by applying
the injective ambient relative map, rewriting composition and the image
of the compact support, and using the two displayed transport equations. -/
theorem compactOrientation_map_of_common_absolute
    {X Y M : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace M] [T2Space M]
    (n : ℕ) (f : ContinuousMap X Y) (hf : Function.Injective f)
    (g : ContinuousMap Y M) (hg : _root_.Topology.IsOpenEmbedding g)
    (o : AbsoluteOrientation n M)
    (cX : CompactOrientation n X) (cY : CompactOrientation n Y)
    (hX : ∀ K : Compacts X,
      integralRelativeHomologyMap n (g.comp f)
        (mapsTo_iff_image_subset.mpr (image_compl_subset (hg.injective.comp hf)))
        (cX.classAt K) =
          integralAbsoluteToRelative n
            (K.map (g.comp f) (g.comp f).continuous : Set M)ᶜ o.fundamentalClass)
    (hY : ∀ L : Compacts Y,
      integralRelativeHomologyMap n g
        (mapsTo_iff_image_subset.mpr (image_compl_subset hg.injective))
        (cY.classAt L) =
          integralAbsoluteToRelative n
            (L.map g g.continuous : Set M)ᶜ o.fundamentalClass) :
    ∀ K : Compacts X,
      integralRelativeHomologyMap n f
        (mapsTo_iff_image_subset.mpr (image_compl_subset hf)) (cX.classAt K) =
          cY.classAt (K.map f f.continuous) := by
  exact integralRelativeHomology_family_map_of_comp n f g hf hg
    cX.classAt cY.classAt
    (fun K => integralAbsoluteToRelative n (K : Set M)ᶜ o.fundamentalClass) hX hY

/-- The public vendor existence theorem implies naturality for any cap
maps satisfying its representative formula; the formula determines them. -/
theorem capMaps_natural
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (k m : ℕ) (f : ContinuousMap X Y) (hf : _root_.Topology.IsOpenEmbedding f)
    (cX : CompactOrientation (k + m) X) (cY : CompactOrientation (k + m) Y)
    (hc : ∀ K : Compacts X,
      integralRelativeHomologyMap (k + m) f
        (mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)) (cX.classAt K) =
          cY.classAt (K.map f f.continuous))
    (DX : integralCompactlySupportedCohomology k X →ₗ[ℤ] integralSingularHomology m X)
    (DY : integralCompactlySupportedCohomology k Y →ₗ[ℤ] integralSingularHomology m Y)
    (hDX : ∀ (K : Compacts X) (α : integralRelativeCohomology k (K : Set X)ᶜ),
      DX (integralRelativeToCompactlySupportedCohomology k K α) =
        integralRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m α (cX.classAt K))
    (hDY : ∀ (L : Compacts Y) (β : integralRelativeCohomology k (L : Set Y)ᶜ),
      DY (integralRelativeToCompactlySupportedCohomology k L β) =
        integralRelativeCohomologyCapToAbsolute (L : Set Y)ᶜ k m β (cY.classAt L)) :
    (integralSingularHomologyMap m f).comp DX =
      DY.comp (integralCompactlySupportedCohomologyPushforward k f hf) := by
  obtain ⟨A, B, hA, hB, hAB⟩ :=
    exists_integralCompactlySupportedCohomology_cap_natural k m f hf
      cX.classAt cY.classAt cX.restriction cY.restriction hc
  have hAD : A = DX := integralCompactlySupportedCohomology_hom_ext k
    (fun K α => (hA K α).trans (hDX K α).symm)
  have hBD : B = DY := integralCompactlySupportedCohomology_hom_ext k
    (fun K α => (hB K α).trans (hDY K α).symm)
  rwa [hAD, hBD] at hAB

/-- Cap duality together with its full transport to the fixed ambient
class.  This records the data already constructed in AmbientOrientation. -/
structure OpenCapDuality {M : Type} [TopologicalSpace M]
    (k m : ℕ) (o : AbsoluteOrientation (k + m) M)
    (U : Set M) (hU : IsOpen U) where
  orientation : CompactOrientation (k + m) U
  transport : ∀ K : Compacts U,
    integralRelativeHomologyMap (k + m) (singularSubspaceInclusion U)
      (mapsTo_iff_image_subset.mpr
        (image_compl_subset hU.isOpenEmbedding_subtypeVal.injective))
      (orientation.classAt K) =
        integralAbsoluteToRelative (k + m)
          (K.map (singularSubspaceInclusion U)
            (singularSubspaceInclusion U).continuous : Set M)ᶜ o.fundamentalClass
  duality : integralCompactlySupportedCohomology k U ≃ₗ[ℤ] integralSingularHomology m U
  cap_formula : ∀ (K : Compacts U) (α : integralRelativeCohomology k (K : Set U)ᶜ),
    duality (integralRelativeToCompactlySupportedCohomology k K α) =
      integralRelativeCohomologyCapToAbsolute (K : Set U)ᶜ k m α (orientation.classAt K)

/-- The ambient constructor provides this data for every open subset. -/
theorem openCapDuality_nonempty
    {E M : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (o : AbsoluteOrientation (k + m) M) (U : Set M) (hU : IsOpen U) :
    Nonempty (OpenCapDuality k m o U hU) := by
  obtain ⟨c, hc, e, he⟩ := open_subset_integral_cap_duality_of_absolute
    (E := E) k m hkm o U hU
  exact ⟨⟨c, hc, e, he⟩⟩

/-- Make the choices once for each open set.  Naturality below applies
to any such choices because their ambient transport fixes the classes. -/
def openCapDualityOfAbsolute
    {E M : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (o : AbsoluteOrientation (k + m) M) (U : Set M) (hU : IsOpen U) :
    OpenCapDuality k m o U hU :=
  Classical.choice (openCapDuality_nonempty (E := E) k m hkm o U hU)

/-- Nested open subsets inherit compatible orientation classes from
their common ambient absolute class.  Coherence is a conclusion. -/
theorem OpenCapDuality.orientation_natural
    {M : Type} [TopologicalSpace M] [T2Space M]
    {k m : ℕ} {o : AbsoluteOrientation (k + m) M}
    {U V : Set M} {hU : IsOpen U} {hV : IsOpen V}
    (dU : OpenCapDuality k m o U hU) (dV : OpenCapDuality k m o V hV)
    (hUV : U ⊆ V) :
    ∀ K : Compacts U,
      integralRelativeHomologyMap (k + m) (ContinuousMap.inclusion hUV)
        (mapsTo_iff_image_subset.mpr (image_compl_subset (Set.inclusion_injective hUV)))
        (dU.orientation.classAt K) =
          dV.orientation.classAt
            (K.map (ContinuousMap.inclusion hUV) (ContinuousMap.inclusion hUV).continuous) := by
  exact compactOrientation_map_of_common_absolute (k + m)
    (ContinuousMap.inclusion hUV) (Set.inclusion_injective hUV)
    (singularSubspaceInclusion V) hV.isOpenEmbedding_subtypeVal o
    dU.orientation dV.orientation dU.transport dV.transport

/-- The actual inclusion/extension-by-zero square commutes strictly.
There is no independently supplied orientation-coherence hypothesis. -/
theorem OpenCapDuality.natural
    {M : Type} [TopologicalSpace M] [T2Space M]
    {k m : ℕ} {o : AbsoluteOrientation (k + m) M}
    {U V : Set M} {hU : IsOpen U} {hV : IsOpen V}
    (dU : OpenCapDuality k m o U hU) (dV : OpenCapDuality k m o V hV)
    (hUV : U ⊆ V) :
    (integralSingularHomologyMap m (ContinuousMap.inclusion hUV)).comp dU.duality.toLinearMap =
      dV.duality.toLinearMap.comp
        (integralCompactlySupportedCohomologyPushforward k (ContinuousMap.inclusion hUV)
          (_root_.Topology.IsOpenEmbedding.inclusion hUV
            (hU.preimage continuous_subtype_val))) := by
  exact capMaps_natural k m (ContinuousMap.inclusion hUV)
    (_root_.Topology.IsOpenEmbedding.inclusion hUV (hU.preimage continuous_subtype_val))
    dU.orientation dV.orientation (dU.orientation_natural dV hUV)
    dU.duality.toLinearMap dV.duality.toLinearMap dU.cap_formula dV.cap_formula

/-- Naturality for the one chosen cap duality on each ambient open set,
in every pair of complementary degrees. -/
theorem openCapDualityOfAbsolute_natural
    {E M : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (o : AbsoluteOrientation (k + m) M)
    (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    (integralSingularHomologyMap m (ContinuousMap.inclusion hUV)).comp
        (openCapDualityOfAbsolute (E := E) k m hkm o U hU).duality.toLinearMap =
      (openCapDualityOfAbsolute (E := E) k m hkm o V hV).duality.toLinearMap.comp
        (integralCompactlySupportedCohomologyPushforward k (ContinuousMap.inclusion hUV)
          (_root_.Topology.IsOpenEmbedding.inclusion hUV
            (hU.preimage continuous_subtype_val))) :=
  OpenCapDuality.natural
    (openCapDualityOfAbsolute (E := E) k m hkm o U hU)
    (openCapDualityOfAbsolute (E := E) k m hkm o V hV) hUV

/-- The actual S³ family in degrees H_c² and H₁, oriented everywhere
by the one fundamental class constructed in AmbientOrientation. -/
def sphereThreeOpenHc2H1 (U : Set SphereThree) (hU : IsOpen U) :
    OpenCapDuality 2 1 sphereThreeOrientation U hU :=
  openCapDualityOfAbsolute (E := EuclideanSpace ℝ (Fin 3)) 2 1 (by simp)
    sphereThreeOrientation U hU

theorem sphereThree_open_Hc2_H1_natural
    (U V : Set SphereThree) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    (integralSingularHomologyMap 1 (ContinuousMap.inclusion hUV)).comp
        (sphereThreeOpenHc2H1 U hU).duality.toLinearMap =
      (sphereThreeOpenHc2H1 V hV).duality.toLinearMap.comp
        (integralCompactlySupportedCohomologyPushforward 2 (ContinuousMap.inclusion hUV)
          (_root_.Topology.IsOpenEmbedding.inclusion hUV
            (hU.preimage continuous_subtype_val))) :=
  OpenCapDuality.natural (sphereThreeOpenHc2H1 U hU) (sphereThreeOpenHc2H1 V hV) hUV

/-- Elementwise form of the same actual naturality square. -/
theorem sphereThree_open_Hc2_H1_natural_apply
    (U V : Set SphereThree) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (α : integralCompactlySupportedCohomology 2 U) :
    integralSingularHomologyMap 1 (ContinuousMap.inclusion hUV)
        ((sphereThreeOpenHc2H1 U hU).duality α) =
      (sphereThreeOpenHc2H1 V hV).duality
        (integralCompactlySupportedCohomologyPushforward 2 (ContinuousMap.inclusion hUV)
          (_root_.Topology.IsOpenEmbedding.inclusion hUV
            (hU.preimage continuous_subtype_val)) α) :=
  LinearMap.congr_fun (sphereThree_open_Hc2_H1_natural U V hU hV hUV) α

end RauzyN4.R148AmbientCapNaturality

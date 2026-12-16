import DifferentialGeometry.Topology.Homology.CompactHomologyOpenEmbedding
import DifferentialGeometry.Topology.Homology.CompactHomologyLocalGenerators
import DifferentialGeometry.Topology.Homology.CompactlySupportedCohomology.Manifold
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldHomologyGenerator
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

/-!
An ambient absolute fundamental class restricts to compatible compact-support
orientation classes on every open subset.  The established integral cap
duality theorem then applies to those open subsets.  The final specialization
uses the actual standard three-sphere and arbitrary compact complements.

All homology and cohomology objects below are the vendor's actual singular
integer objects.  No smoothness, PL structure, local flatness, or duality
assumption is imposed on the compact set being removed.  No Q/Z coefficient
change or compactum Alexander comparison is asserted here.
-/
noncomputable section
open Set TopologicalSpace
open scoped Manifold
open DifferentialGeometry.Topology
namespace RauzyN4.R148AmbientOrientation
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- An actual ambient top class, with its actual local images generating
the point-relative integer homology groups. -/
structure AbsoluteOrientation (n : ℕ) (X : Type) [TopologicalSpace X] where
  fundamentalClass : integralSingularHomology n X
  localGenerator : ∀ p : X, Function.Bijective (fun z : ℤ =>
    z • integralAbsoluteToRelative n ({p}ᶜ : Set X) fundamentalClass)

/-- Compatible actual relative classes over every compact support. -/
structure CompactOrientation (n : ℕ) (X : Type) [TopologicalSpace X] where
  classAt : ∀ K : Compacts X, integralRelativeHomology n (K : Set X)ᶜ
  restriction : ∀ (K L : Compacts X) (h : K ≤ L),
    integralRelativeHomologyMap n (ContinuousMap.id X)
      (show (L : Set X)ᶜ ⊆ (K : Set X)ᶜ from compl_subset_compl.mpr h)
      (classAt L) = classAt K
  localGenerator : ∀ p : X, Function.Bijective (fun z : ℤ => z • classAt {p})

/-- Restriction is constructed by genuine open excision.  The final field
records the transport equation back to the supplied ambient class. -/
theorem exists_compactOrientation_restriction
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (n : ℕ) (f : ContinuousMap X Y) (hf : _root_.Topology.IsOpenEmbedding f)
    (o : AbsoluteOrientation n Y) :
    ∃ c : CompactOrientation n X,
      ∀ K : Compacts X, integralRelativeHomologyMap n f
        (mapsTo_iff_image_subset.mpr (image_compl_subset hf.injective)) (c.classAt K) =
          integralAbsoluteToRelative n (K.map f f.continuous : Set Y)ᶜ
            o.fundamentalClass := by
  obtain ⟨c, ⟨hc, htransport⟩, _⟩ :=
    exists_unique_compact_homology_family_of_absolute_of_isOpenEmbedding
      n f hf o.fundamentalClass
  have hp : ∀ p : X, Function.Bijective (fun z : ℤ => z • c {p}) := by
    intro p
    exact (compact_homology_family_local_generator_iff_of_isOpenEmbedding
      n f hf p c
      (fun K => integralAbsoluteToRelative n (K : Set Y)ᶜ o.fundamentalClass)
      (htransport {p})).mpr (o.localGenerator (f p))
  exact ⟨⟨c, hc, hp⟩, htransport⟩

/-- The simply connected compact ambient-manifold theorem supplies the
absolute orientation input.  This is a theorem about the ambient M. -/
theorem absoluteOrientation_nonempty_of_simplyConnected
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] [CompactSpace M] [SimplyConnectedSpace M] :
    Nonempty (AbsoluteOrientation (Module.finrank ℝ E) M) := by
  obtain ⟨a, _, ha⟩ :=
    exists_integralSingularHomology_generator_of_simplyConnected (E := E) (M := M)
  exact ⟨⟨a, ha⟩⟩

/-- Every open subset of an oriented charted ambient space has actual
integral compact-support cap duality.  The cap formula fixes the map; its
bijectivity is proved by the established ambient open-manifold theorem. -/
theorem open_subset_integral_cap_duality_of_absolute
    {E M : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (o : AbsoluteOrientation (k + m) M) (U : Set M) (hU : IsOpen U) :
    ∃ c : CompactOrientation (k + m) U,
      (∀ K : Compacts U, integralRelativeHomologyMap (k + m)
        (singularSubspaceInclusion U)
        (mapsTo_iff_image_subset.mpr
          (image_compl_subset hU.isOpenEmbedding_subtypeVal.injective)) (c.classAt K) =
          integralAbsoluteToRelative (k + m)
            (K.map (singularSubspaceInclusion U)
              (singularSubspaceInclusion U).continuous : Set M)ᶜ o.fundamentalClass) ∧
      ∃ e : integralCompactlySupportedCohomology k U ≃ₗ[ℤ]
        integralSingularHomology m U,
        ∀ (K : Compacts U) (α : integralRelativeCohomology k (K : Set U)ᶜ),
          e (integralRelativeToCompactlySupportedCohomology k K α) =
            integralRelativeCohomologyCapToAbsolute (K : Set U)ᶜ k m α (c.classAt K) := by
  obtain ⟨c, hc⟩ := exists_compactOrientation_restriction (k + m)
    (singularSubspaceInclusion U) hU.isOpenEmbedding_subtypeVal o
  obtain ⟨D, hD, _⟩ := exists_unique_integralCompactlySupportedCohomology_cap
    k m c.classAt c.restriction
  have hbij : Function.Bijective D :=
    integralCompactlySupportedCohomology_cap_bijective_of_isOpen_of_chartedSpace
      (E := E) U hU k m hkm c.classAt c.restriction c.localGenerator D hD
  refine ⟨c, hc, LinearEquiv.ofBijective D hbij, ?_⟩
  intro K α
  exact hD K α

/-- The standard three-sphere supplies its own orientation class.  No
orientation or sphere recognition hypothesis about a removed set occurs. -/
theorem sphereThree_absoluteOrientation_nonempty :
    Nonempty (AbsoluteOrientation 3 SphereThree) := by
  simpa using absoluteOrientation_nonempty_of_simplyConnected
    (E := EuclideanSpace ℝ (Fin 3)) (M := SphereThree)

def sphereThreeOrientation : AbsoluteOrientation 3 SphereThree :=
  Classical.choice sphereThree_absoluteOrientation_nonempty

/-- Actual compact orientation classes on every open subset of S³, with
the full transport equation to one fixed ambient fundamental class. -/
theorem sphereThree_open_compactOrientation (U : Set SphereThree) (hU : IsOpen U) :
    ∃ c : CompactOrientation 3 U,
      ∀ K : Compacts U, integralRelativeHomologyMap 3
        (singularSubspaceInclusion U)
        (mapsTo_iff_image_subset.mpr
          (image_compl_subset hU.isOpenEmbedding_subtypeVal.injective)) (c.classAt K) =
          integralAbsoluteToRelative 3
            (K.map (singularSubspaceInclusion U)
              (singularSubspaceInclusion U).continuous : Set SphereThree)ᶜ
            sphereThreeOrientation.fundamentalClass :=
  exists_compactOrientation_restriction 3 (singularSubspaceInclusion U)
    hU.isOpenEmbedding_subtypeVal sphereThreeOrientation

/-- The degree needed by the neighborhood-cohomology route: genuine
H_c²(U;ℤ) ≃ H₁(U;ℤ), retaining the cap representative formula. -/
theorem sphereThree_open_Hc2_H1 (U : Set SphereThree) (hU : IsOpen U) :
    ∃ c : CompactOrientation 3 U,
      (∀ K : Compacts U, integralRelativeHomologyMap 3
        (singularSubspaceInclusion U)
        (mapsTo_iff_image_subset.mpr
          (image_compl_subset hU.isOpenEmbedding_subtypeVal.injective)) (c.classAt K) =
          integralAbsoluteToRelative 3
            (K.map (singularSubspaceInclusion U)
              (singularSubspaceInclusion U).continuous : Set SphereThree)ᶜ
            sphereThreeOrientation.fundamentalClass) ∧
      ∃ e : integralCompactlySupportedCohomology 2 U ≃ₗ[ℤ]
        integralSingularHomology 1 U,
        ∀ (K : Compacts U) (α : integralRelativeCohomology 2 (K : Set U)ᶜ),
          e (integralRelativeToCompactlySupportedCohomology 2 K α) =
            integralRelativeCohomologyCapToAbsolute (K : Set U)ᶜ 2 1 α (c.classAt K) := by
  exact open_subset_integral_cap_duality_of_absolute
    (E := EuclideanSpace ℝ (Fin 3)) 2 1 (by simp) sphereThreeOrientation U hU

theorem sphereThree_closed_complement_Hc2_H1
    (K : Set SphereThree) (hK : IsClosed K) :
    Nonempty (integralCompactlySupportedCohomology 2 (Kᶜ : Set SphereThree) ≃ₗ[ℤ]
      integralSingularHomology 1 (Kᶜ : Set SphereThree)) := by
  obtain ⟨_, _, e, _⟩ := sphereThree_open_Hc2_H1 Kᶜ hK.isOpen_compl
  exact ⟨e⟩

/-- Arbitrary compact sets are allowed; K has no manifold, PL, ANR, or
local-homology input.  This remains compact-support Poincaré duality on Kᶜ. -/
theorem sphereThree_compact_complement_Hc2_H1
    (K : Set SphereThree) (hK : IsCompact K) :
    Nonempty (integralCompactlySupportedCohomology 2 (Kᶜ : Set SphereThree) ≃ₗ[ℤ]
      integralSingularHomology 1 (Kᶜ : Set SphereThree)) :=
  sphereThree_closed_complement_Hc2_H1 K hK.isClosed

end RauzyN4.R148AmbientOrientation

import RauzyN4.OrdinaryTraceReconstruction
import RauzyN4.MixedTraceOriginalSources

/-! Ordinary finite-source reconstruction for the actual original cofinal cores.

The same actual terminal has fixed component anchors and fixed connectors.
Its component images and the actual finite supplementary list ordinarily
generate the original ambient group. The chart inverse and original
basepoint transport are explicit; no original local kernel is redefined.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalOrdinaryTerminal

open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction MixedTraceComponentSources MixedTraceOriginalSources
open OrdinaryComponentMarking OrdinaryBasedImage
open OrdinaryPLCore RelativeSurfaceGeometry ExteriorGeneratorExhaustion
open OriginalCofinalCoreCertified GeneratorCoreAmbientBridge
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {U : Set stablePlane} {b : U}

/-- Every actual cofinal stage internally pays for its original generation
and its actual terminating trace; no terminal generating premise is supplied. -/
theorem actual_cofinal_stage_ordinary_reconstruction
    (F : SaturatedExhaustion U b) (hU : IsOpen U) (i : ℕ) :
    ∃ (n : ℕ) (T : MultiCoreIn (stableChart '' U))
      (M : ComponentMarking T (coordinateAnchor b))
      (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))),
      ActualMixedTrace (coordinateMultiCore (F.core i)) T n ∧
      SupplementedTrace (coordinateAnchor b) (coordinateMultiCore (F.core i)) T n L ∧
      BiIncompressible (by simp [R3Coordinates]) T ∧
      n + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
      L.length ≤ n ∧ L.length + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
      Subgroup.closure (M.loops ∪ loopSet L) = ⊤ := by
  obtain ⟨n, T, htrace, hbi, hcost⟩ :=
    MixedCoreSaturationCertified.original_frozen_goal (stableChart '' U)
      (stableChart.isOpenMap U hU) (by simp [R3Coordinates])
      (coordinateMultiCore (F.core i))
  obtain ⟨anchors, connectors, L, hrecord, hlen, himage⟩ :=
    OrdinaryTraceReconstruction.from_connected_source_exact (coordinateAnchor b)
      (coordinate_connected (F.core i)) (coordinateBase (F.core i)) (Path.refl _) htrace
  let M : ComponentMarking T (coordinateAnchor b) :=
    fun c => ⟨anchors c, connectors c⟩
  have hsurj : Function.Surjective
      (transportedMap (ContinuousMap.inclusion (coordinateMultiCore (F.core i)).inside)
        (coordinateBase (F.core i)) (Path.refl (coordinateAnchor b))) :=
    (fundamentalGroupChangeBasepoint (Path.refl (coordinateAnchor b))).surjective.comp
      (coordinate_generates (F.core i))
  have hgen := ActualAmbientHandleImage.range_eq_top_of_surjective _ hsurj
  have hmarked : Subgroup.closure (M.loops ∪ loopSet L) = ⊤ :=
    himage.symm.trans hgen
  exact ⟨n, T, M, L, htrace, hrecord, hbi, hcost, hlen, by omega, hmarked⟩

def originalMarkedLoops (b : U) (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b)) : Set (FundamentalGroup U b) :=
  chartBackMap b '' M.loops

/-- The transported generator uses this component's fixed original marking,
followed by the actual chart inverse and its actual basepoint path. -/
theorem chartBackMap_component_apply
    (b : U) (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b))
    (c : ConnectedComponents T.carrier)
    (γ : FundamentalGroup (connectedComponentComplex T.complex c).space (M c).point) :
    chartBackMap b
        (transportedMap (componentToAmbient T c) (M c).point (M c).connector γ) =
      transportedMap ((chartImageToOriginal U).comp (componentToAmbient T c)) (M c).point
        ((chartBackPath b).trans ((M c).connector.map (chartImageToOriginal U).continuous)) γ := by
  change transportedMap (chartImageToOriginal U) (coordinateAnchor b) (chartBackPath b)
      (fundamentalGroupChangeBasepoint (M c).connector
        (FundamentalGroup.map (componentToAmbient T c) (M c).point γ)) = _
  rw [transportedMap_reanchor]
  exact transportedMap_comp (chartImageToOriginal U) (componentToAmbient T c)
    (M c).point
    ((chartBackPath b).trans ((M c).connector.map (chartImageToOriginal U).continuous)) γ

/-- This is precisely one fixed literal map per actual component, not the
union over all possible ambient connectors. -/
theorem originalMarkedLoops_eq_literal
    (b : U) (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b)) :
    originalMarkedLoops b T M =
      {g | ∃ (c : ConnectedComponents T.carrier)
        (γ : FundamentalGroup (connectedComponentComplex T.complex c).space (M c).point),
        transportedMap ((chartImageToOriginal U).comp (componentToAmbient T c)) (M c).point
          ((chartBackPath b).trans ((M c).connector.map (chartImageToOriginal U).continuous)) γ = g} := by
  ext g
  constructor
  · rintro ⟨h, ⟨c, γ, rfl⟩, rfl⟩
    exact ⟨c, γ, (chartBackMap_component_apply b T M c γ).symm⟩
  · rintro ⟨c, γ, hγ⟩
    refine ⟨transportedMap (componentToAmbient T c) (M c).point (M c).connector γ,
      ⟨c, γ, rfl⟩, ?_⟩
    exact (chartBackMap_component_apply b T M c γ).trans hγ

/-- Return the same terminal, same finite supplementary list, and fixed
component sources to the same original group at the same original b. -/
theorem actual_original_cofinal_stage_ordinary_reconstruction
    (F : SaturatedExhaustion U b) (hU : IsOpen U) (i : ℕ) :
    ∃ (n : ℕ) (T : MultiCoreIn (stableChart '' U))
      (M : ComponentMarking T (coordinateAnchor b))
      (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))),
      ActualMixedTrace (coordinateMultiCore (F.core i)) T n ∧
      SupplementedTrace (coordinateAnchor b) (coordinateMultiCore (F.core i)) T n L ∧
      BiIncompressible (by simp [R3Coordinates]) T ∧
      n + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
      (L.map (chartBackMap b)).length ≤ n ∧
      (L.map (chartBackMap b)).length + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
      Subgroup.closure
        (originalMarkedLoops b T M ∪ loopSet (L.map (chartBackMap b))) = ⊤ := by
  obtain ⟨n, T, M, L, htrace, hrecord, hbi, hcost, hlen, hlcost, hgen⟩ :=
    actual_cofinal_stage_ordinary_reconstruction F hU i
  have hback := (OrdinaryBasedImage.closure_image_eq_range
    (chartBackMap b) (M.loops ∪ loopSet L) hgen).trans
      (ActualAmbientHandleImage.range_eq_top_of_surjective
        (chartBackMap b) (chartBackMap_surjective b))
  rw [Set.image_union, image_loopSet] at hback
  exact ⟨n, T, M, L, htrace, hrecord, hbi, hcost,
    by simpa using hlen, by simpa using hlcost, hback⟩

end RauzyN4.OriginalOrdinaryTerminal

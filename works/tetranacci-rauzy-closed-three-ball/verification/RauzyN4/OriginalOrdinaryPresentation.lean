import RauzyN4.OriginalOrdinaryTerminal
import RauzyN4.OrdinarySourcePresentation
import RauzyN4.OriginalTerminalAmbientCertified

/-! Actual finite free-product sources for the original ambient group.

The component factors are the genuine terminal component fundamental groups
at their produced anchors. The integer factors evaluate at the actual
supplementary loops. Exact range, surjectivity, and component faithfulness
are stated for these literal maps in the unchanged original U and b.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalOrdinaryPresentation

open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction MixedTraceComponentSources MixedTraceOriginalSources
open OrdinaryComponentMarking OriginalOrdinaryTerminal OriginalTerminalAmbientCertified
open OrdinaryPLCore RelativeSurfaceGeometry ExteriorGeneratorExhaustion
open OriginalCofinalCoreCertified GeneratorCoreAmbientBridge
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {U : Set stablePlane} {b : U}

abbrev ComponentGroup (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b)) (c : ConnectedComponents T.carrier) :=
  FundamentalGroup (connectedComponentComplex T.complex c).space (M c).point

def componentMap (b : U) (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b)) (c : ConnectedComponents T.carrier) :
    ComponentGroup T M c →* FundamentalGroup U b :=
  transportedMap ((chartImageToOriginal U).comp (componentToAmbient T c)) (M c).point
    ((chartBackPath b).trans ((M c).connector.map (chartImageToOriginal U).continuous))

def supplementAt (b : U)
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b)))
    (j : Fin L.length) : FundamentalGroup U b := chartBackMap b (L.get j)

abbrev Source (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b))
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))) :=
  OrdinarySourcePresentation.Source (ComponentGroup T M) L.length

def evaluation (b : U) (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b))
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))) :
    Source T M L →* FundamentalGroup U b :=
  OrdinarySourcePresentation.evaluation (ComponentGroup T M)
    (componentMap b T M) (supplementAt b L)

theorem finite_actual_factor_index
    (T : MultiCoreIn (stableChart '' U))
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))) :
    Finite (ConnectedComponents T.carrier ⊕ Fin L.length) := by
  letI : Finite (ConnectedComponents T.carrier) := finite_connectedComponents_space T.complex
  infer_instance

theorem supplementAt_range (b : U)
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))) :
    Set.range (supplementAt b L) = loopSet (L.map (chartBackMap b)) := by
  ext g
  constructor
  · rintro ⟨j, rfl⟩
    exact List.mem_map.mpr ⟨L.get j, List.get_mem L j, rfl⟩
  · intro hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hx
    exact ⟨j, congrArg (chartBackMap b) hj⟩

theorem actual_generators_eq (b : U) (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b))
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))) :
    OrdinarySourcePresentation.generators (ComponentGroup T M)
        (componentMap b T M) (supplementAt b L) =
      originalMarkedLoops b T M ∪ loopSet (L.map (chartBackMap b)) := by
  change {g | ∃ c x, componentMap b T M c x = g} ∪ Set.range (supplementAt b L) = _
  have hc : {g | ∃ c x, componentMap b T M c x = g} = originalMarkedLoops b T M :=
    (originalMarkedLoops_eq_literal b T M).symm
  rw [hc, supplementAt_range]

/-- This exact image identity does not require ambient generation. -/
theorem evaluation_range (b : U) (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b))
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))) :
    (evaluation b T M L).range =
      Subgroup.closure (originalMarkedLoops b T M ∪ loopSet (L.map (chartBackMap b))) := by
  rw [evaluation, OrdinarySourcePresentation.evaluation_range, actual_generators_eq]

theorem evaluation_component (b : U) (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b))
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b)))
    (c : ConnectedComponents T.carrier) (x : ComponentGroup T M c) :
    evaluation b T M L
        (OrdinarySourcePresentation.componentOf (ComponentGroup T M) L.length c x) =
      componentMap b T M c x :=
  OrdinarySourcePresentation.evaluation_component _ _ _ _ _

theorem evaluation_loop (b : U) (T : MultiCoreIn (stableChart '' U))
    (M : ComponentMarking T (coordinateAnchor b))
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b)))
    (j : Fin L.length) :
    evaluation b T M L
        (OrdinarySourcePresentation.loopGenerator (ComponentGroup T M) L.length j) =
      chartBackMap b (L.get j) :=
  OrdinarySourcePresentation.evaluation_loop _ _ _ _

theorem actual_component_evaluation_injective (b : U) (hU : IsOpen U)
    (T : MultiCoreIn (stableChart '' U))
    (hT : BiIncompressible (by simp [R3Coordinates]) T)
    (M : ComponentMarking T (coordinateAnchor b))
    (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b)))
    (c : ConnectedComponents T.carrier) :
    Function.Injective ((evaluation b T M L).comp
      (OrdinarySourcePresentation.componentOf (ComponentGroup T M) L.length c)) :=
  OrdinarySourcePresentation.component_evaluation_injective _ _ _ c
    (original_component_transport_injective hU T hT c (M c).point
      ((chartBackPath b).trans ((M c).connector.map (chartImageToOriginal U).continuous)))

/-- The actual cofinal stage produces a surjective literal source map and
faithful terminal factors using the same T, marking, list and original group. -/
theorem actual_original_stage_presentation
    (F : SaturatedExhaustion U b) (hU : IsOpen U) (i : ℕ) :
    ∃ (n : ℕ) (T : MultiCoreIn (stableChart '' U))
      (M : ComponentMarking T (coordinateAnchor b))
      (L : List (FundamentalGroup (stableChart '' U) (coordinateAnchor b))),
      ActualMixedTrace (coordinateMultiCore (F.core i)) T n ∧
      SupplementedTrace (coordinateAnchor b) (coordinateMultiCore (F.core i)) T n L ∧
      BiIncompressible (by simp [R3Coordinates]) T ∧
      n + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
      L.length ≤ n ∧ L.length + cost T ≤ cost (coordinateMultiCore (F.core i)) ∧
      Subgroup.closure (originalMarkedLoops b T M ∪ loopSet (L.map (chartBackMap b))) = ⊤ ∧
      Function.Surjective (evaluation b T M L) ∧
      ∀ c : ConnectedComponents T.carrier,
        Function.Injective ((evaluation b T M L).comp
          (OrdinarySourcePresentation.componentOf (ComponentGroup T M) L.length c)) := by
  obtain ⟨n, T, M, L, ht, hs, hbi, hc, hl, hlc, hg⟩ :=
    actual_original_cofinal_stage_ordinary_reconstruction F hU i
  have he : Function.Surjective (evaluation b T M L) := by
    intro g
    have hmem : g ∈ (evaluation b T M L).range := by
      rw [evaluation_range, hg]
      trivial
    exact hmem
  exact ⟨n, T, M, L, ht, hs, hbi, hc, by simpa using hl, by simpa using hlc,
    hg, he, actual_component_evaluation_injective b hU T hbi M L⟩

end RauzyN4.OriginalOrdinaryPresentation

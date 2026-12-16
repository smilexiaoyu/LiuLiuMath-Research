import RauzyN4.ExteriorGeneratorExhaustion
import RauzyN4.FrozenCofinalExteriorGoal

/-! Actual cofinal saturated cores in the original n4 captured components.

The family has one fixed original U and anchor b.  Its stage geometries,
local exterior traces, ordinary tail captures and compact cofinality come
from the same recursively chosen sequence.  The additional boundary maps
land in the whole closed exterior of each actual coordinate core.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalCofinalExteriorCertified

open OrdinaryPLCore RelativeSurfaceGeometry OriginalExteriorSaturation
open ExteriorSaturationGoal ExteriorBoundaryInjectivity ExteriorGeneratorExhaustion
open TerminalGeneratorShell TuckerCompactSurgery CofinalExteriorGoal
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Every actual stage boundary injects into that same stage's closed exterior
in the fixed chart image of the original U, at every boundary basepoint. -/
theorem actual_stage_boundary_exterior_injective
    {U : Set stablePlane} {b : U} (F : SaturatedExhaustion U b) (hU : IsOpen U)
    (i : ℕ) (c : ConnectedComponents (boundaryComplex 3 (F.core i).complex).space)
    (x : (connectedComponentComplex (boundaryComplex 3 (F.core i).complex) c).space) :
    Function.Injective (FundamentalGroup.map
      (boundaryComponentExteriorInclusion (F.core i).complex (F.core i).manifold
        (by simp [R3Coordinates]) (stableChart '' U)
        (GeneratorCoreAmbientBridge.coordinateInside (F.core i)) c) x) := by
  exact exterior_saturated_boundary_injective (stableChart '' U)
    (stableChart.isOpenMap U hU) (by simp [R3Coordinates])
    (coordinateCore (F.core i)) (F.saturated i) c x

/-- Expanded, independent consumption of a produced family.  In particular,
compact cofinality is quantified over every compact D and the boundary
source/target are the actual finite stage and its whole closed exterior. -/
theorem expanded_conclusion_of_saturated_exhaustion
    {U : Set stablePlane} {b : U} (C₀ : GeneratorCore U b)
    (F : SaturatedExhaustion U b) (hU : IsOpen U)
    (h₀ : plCarrier C₀.complex ⊆ interior (F.carrier 0)) :
    ∃ C : ℕ → GeneratorCore U b,
      plCarrier C₀.complex ⊆ interior (plCarrier (C 0).complex) ∧
      (∀ i, plCarrier (C i).complex ⊆ interior (plCarrier (C (i + 1)).complex)) ∧
      (∀ D : Set stablePlane, IsCompact D → D ⊆ U →
        ∃ i, D ⊆ interior (plCarrier (C i).complex)) ∧
      (∀ i, Captures U (plCarrier (C i).complex) (plCarrier (C (i + 1)).complex)) ∧
      (∀ i, ExteriorSaturated (coordinateCore (C i))) ∧
      ∀ i (c : ConnectedComponents (boundaryComplex 3 (C i).complex).space)
        (x : (connectedComponentComplex (boundaryComplex 3 (C i).complex) c).space),
        Function.Injective (FundamentalGroup.map
          (boundaryComponentExteriorInclusion (C i).complex (C i).manifold
            (by simp [R3Coordinates]) (stableChart '' U)
            (GeneratorCoreAmbientBridge.coordinateInside (C i)) c) x) := by
  refine ⟨F.core, h₀, F.nested, ?_, F.captures, F.saturated, ?_⟩
  · exact fun D hD hDU => F.compact_cofinal D hD hDU
  · exact fun i c x => actual_stage_boundary_exterior_injective F hU i c x

/-- The independent frozen target is discharged by the actual recursive
producer.  Neither a cofinal family nor stage injectivity is a caller input. -/
theorem original_cofinal_exterior_goal : FrozenCofinalExteriorGoal := by
  intro U b hU hconn hT C₀
  obtain ⟨F, h₀⟩ := exists_saturated_exhaustion C₀ hU hconn hT
  exact expanded_conclusion_of_saturated_exhaustion C₀ F hU h₀

/-- Strong record-valued output: the same chosen family retains every local
trace and source-map invariant, and gains every closed-exterior injection. -/
theorem actual_generator_core_cofinal
    {U : Set stablePlane} {b : U} (C₀ : GeneratorCore U b)
    (hU : IsOpen U) (hconn : IsPathConnected U) (hT : PolyhedralTucker U) :
    ∃ F : SaturatedExhaustion U b,
      plCarrier C₀.complex ⊆ interior (F.carrier 0) ∧
      ∀ i (c : ConnectedComponents (boundaryComplex 3 (F.core i).complex).space)
        (x : (connectedComponentComplex (boundaryComplex 3 (F.core i).complex) c).space),
        Function.Injective (FundamentalGroup.map
          (boundaryComponentExteriorInclusion (F.core i).complex (F.core i).manifold
            (by simp [R3Coordinates]) (stableChart '' U)
            (GeneratorCoreAmbientBridge.coordinateInside (F.core i)) c) x) := by
  obtain ⟨F, h₀⟩ := exists_saturated_exhaustion C₀ hU hconn hT
  exact ⟨F, h₀, fun i c x => actual_stage_boundary_exterior_injective F hU i c x⟩

open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

/-- Every original boundary point, either side, and every requested positive
scale produces one captured U and one fixed original anchor.  The whole
saturated cofinal family and all its local trace records live in this U.
This does not assert a product end or injectivity of a core into U. -/
theorem original_both_sides_cofinal_saturated
    (central : Z4) (hc : IsA3 central) (inside : Bool)
    (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ),
      0 < δ ∧ (∀ c ∈ A, GlobalStops q c) ∧
      ∃ ha : a ∈ interior (carrier A),
        side central inside ∩ Metric.ball p δ ⊆
          pathComponentIn (interior (carrier A)) a ∧
        pathComponentIn (interior (carrier A)) a ⊆
          side central inside ∩ Metric.ball p ε ∧
        let U : Set stablePlane := pathComponentIn (interior (carrier A)) a
        let b : U := ⟨a, mem_pathComponentIn_self ha⟩
        ∃ (C₀ : GeneratorCore U b) (F : SaturatedExhaustion U b),
          plCarrier C₀.complex ⊆ interior (F.carrier 0) ∧
          ∀ i (c : ConnectedComponents (boundaryComplex 3 (F.core i).complex).space)
            (x : (connectedComponentComplex (boundaryComplex 3 (F.core i).complex) c).space),
            Function.Injective (FundamentalGroup.map
              (boundaryComponentExteriorInclusion (F.core i).complex (F.core i).manifold
                (by simp [R3Coordinates]) (stableChart '' U)
                (GeneratorCoreAmbientBridge.coordinateInside (F.core i)) c) x) := by
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall, ⟨C₀⟩⟩ :=
    RelativeSurfaceGeometry.original_both_sides_generator_core central hc inside p hp ε hε
  obtain ⟨F, h₀, hinj⟩ := actual_generator_core_cofinal C₀
    (GlobalFiniteComponents.global_open_component_isOpen A a)
    (isPathConnected_pathComponentIn ha)
    (ActualPLCoreTransfer.actual_component_ordinary_polyhedron_complement_fg q A hA a)
  exact ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall, C₀, F, h₀, hinj⟩

end RauzyN4.OriginalCofinalExteriorCertified

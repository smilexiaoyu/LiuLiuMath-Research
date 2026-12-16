import RauzyN4.OriginalExteriorSaturation
import RauzyN4.ExteriorBoundaryInjectivity
import RauzyN4.FrozenExteriorBoundaryGoal
import RauzyN4.MixedCompressionTermination
import RauzyN4.ActualExteriorRelations

/-! Actual exterior-saturated cores for the original n4 captured components.

The terminal core and its entire finite exterior trace are constructed. The
source maps and generation conclusion still target the same original U.
Every terminal boundary component injects into the entire closed exterior
of that same terminal core, namely the chart image of U minus its interior.
No inclusion of the terminal core into U is asserted to be injective.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalExteriorCoreCertified

open ExteriorSaturationGoal ExteriorBoundaryGoal ExteriorBoundaryInjectivity
open RelativeSurfaceGeometry OrdinaryPLCore OriginalExteriorSaturation
local instance : DecidableEq R3Coordinates := Classical.decEq _
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Consume the independently frozen whole-core disk producer. The supplied
containment proof types the literal inclusion and adds no geometric premise. -/
theorem original_clean_exterior_disk_goal : FrozenCleanExteriorDiskGoal (E := E) := by
  intro U hU hdim C c hsub x g hg hnull
  exact essential_exterior_disk_of_nontrivial_kernel U hU hdim C c x g hg hnull

/-- Consume the independent all-components, all-basepoints exterior target. -/
theorem original_exterior_boundary_goal :
    FrozenExteriorBoundaryInjectivityGoal (E := E) := by
  intro U hU hdim C hsat c hsub x
  exact exterior_saturated_boundary_injective U hU hdim C hsat c x

/-- The independently frozen actual finite-saturation theorem is retained. -/
theorem original_saturation_goal : FrozenExteriorSaturationGoal (E := E) :=
  ExteriorSaturationCertified.actual_exterior_saturation

/-- Strict progress concerns the complete actual exterior boundary. -/
theorem original_complexity_goal : FrozenExteriorComplexityGoal (E := E) :=
  ExteriorSaturationCertified.original_complexity_goal

end General

variable {U : Set stablePlane} {b : U}

/-- The same constructed terminal core simultaneously carries the original
group, its exact source-map identities, and injectivity of every one of its
boundary components into its own whole closed exterior. Nothing is selected
again after the finite trace has been produced. -/
theorem actual_generator_core (C : GeneratorCore U b) (hU : IsOpen U) :
    ∃ (n : ℕ) (R : CoreIn (stableChart '' U))
      (hCR : C.complex.space ⊆ R.carrier),
      ActualExteriorTrace (coordinateCore C) R n ∧ ExteriorSaturated R ∧
      n + cost R ≤ cost (coordinateCore C) ∧ OriginalMapInvariants C R hCR ∧
      Function.Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion (originalInside R)) (originalBase C R hCR)) ∧
      ∀ (c : ConnectedComponents (boundaryComplex 3 R.complex).space)
        (x : (connectedComponentComplex (boundaryComplex 3 R.complex) c).space),
        Function.Injective (FundamentalGroup.map
          (boundaryComponentExteriorInclusion R.complex R.manifold
            (by simp [R3Coordinates]) (stableChart '' U) R.inside c) x) := by
  obtain ⟨n, R, hCR, htrace, hsat, hbound, hmaps, hgen⟩ :=
    actual_generator_core_saturation C hU
  refine ⟨n, R, hCR, htrace, hsat, hbound, hmaps, hgen, ?_⟩
  intro c x
  exact exterior_saturated_boundary_injective (stableChart '' U)
    (stableChart.isOpenMap U hU) (by simp [R3Coordinates]) R hsat c x

/-- Consume the very trace selected above to produce its complete actual
meridian record. These are classes in the initial coordinate complex, at
the stated coordinate basepoint; no original-plCarrier list is substituted.
The ambient map is the actual inclusion into `stableChart '' U`. -/
theorem actual_generator_core_relations_from_trace (C : GeneratorCore U b)
    (R : CoreIn (stableChart '' U)) {n : ℕ}
    (htrace : ActualExteriorTrace (coordinateCore C) R n)
    (x : C.complex.space) :
    ∃ L : List (FundamentalGroup C.complex.space x),
      L.length = n ∧ ActualExteriorRelations.MeridianLiftRecord htrace x L ∧
      (FundamentalGroup.map (ContinuousMap.inclusion
        (ExteriorSaturationCertified.actual_trace_mono htrace)) x).ker =
        Subgroup.normalClosure (FiniteQuotientRelations.relationSet L) ∧
      ∀ g ∈ L, FundamentalGroup.map
        (ContinuousMap.inclusion (GeneratorCoreAmbientBridge.coordinateInside C)) x g = 1 := by
  exact ActualExteriorRelations.actual_trace_relations_original_ambient htrace x

open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture

/-- Full original-scale instance: each original boundary point, either
original side, and every positive requested radius produce one captured
component and one actual exterior-saturated generator in it. The terminal
boundary maps land in `(stableChart '' U) \ interior R.carrier`, not in U. -/
theorem original_both_sides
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
        ∃ (C : GeneratorCore U ⟨a, mem_pathComponentIn_self ha⟩)
          (n : ℕ) (R : CoreIn (stableChart '' U))
          (hCR : C.complex.space ⊆ R.carrier),
          ActualExteriorTrace (coordinateCore C) R n ∧ ExteriorSaturated R ∧
          n + cost R ≤ cost (coordinateCore C) ∧ OriginalMapInvariants C R hCR ∧
          Function.Surjective (FundamentalGroup.map
            (ContinuousMap.inclusion (originalInside R)) (originalBase C R hCR)) ∧
          ∀ (c : ConnectedComponents (boundaryComplex 3 R.complex).space)
            (x : (connectedComponentComplex (boundaryComplex 3 R.complex) c).space),
            Function.Injective (FundamentalGroup.map
              (boundaryComponentExteriorInclusion R.complex R.manifold
                (by simp [R3Coordinates]) (stableChart '' U) R.inside c) x) := by
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall,
      C, n, R, hCR, htrace, hsat, hbound, hmaps, hgen⟩ :=
    original_both_sides_exterior_saturation central hc inside p hp ε hε
  refine ⟨q, A, a, δ, hδ, hA, ha, hcapture, hsmall,
    C, n, R, hCR, htrace, hsat, hbound, hmaps, hgen, ?_⟩
  intro c x
  exact exterior_saturated_boundary_injective
    (stableChart '' pathComponentIn (interior (carrier A)) a)
    (stableChart.isOpenMap _ (GlobalFiniteComponents.global_open_component_isOpen A a))
    (by simp [R3Coordinates]) R hsat c x

end RauzyN4.OriginalExteriorCoreCertified

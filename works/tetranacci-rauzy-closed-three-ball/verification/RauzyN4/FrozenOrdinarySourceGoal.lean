import RauzyN4.OriginalTerminalAmbientCertified

/-! Independently frozen exact ordinary-image goal.

Each terminal component contributes one actual basepoint and one fixed
ambient connector. The target displays the literal initial source map and
ordinary subgroup closure. There is no normality, generation, component
matching, or terminal injectivity premise supplied by the caller.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OrdinarySourceGoal

open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction MixedTraceComponentSources
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def FrozenConnectedTraceOrdinaryImage : Prop :=
  ∀ (U : Set E) (b : U) (A T : MultiCoreIn U) (n : ℕ),
    IsConnected A.carrier →
    ∀ (x : A.carrier)
      (p : Path b (ContinuousMap.inclusion A.inside x)),
      ActualMixedTrace A T n →
      ∃ (anchors : ∀ c : ConnectedComponents T.carrier,
          (connectedComponentComplex T.complex c).space)
        (connectors : ∀ c : ConnectedComponents T.carrier,
          Path b (componentToAmbient T c (anchors c)))
        (L : List (FundamentalGroup U b)),
        SupplementedTrace b A T n L ∧ L.length ≤ n ∧
        (transportedMap (ContinuousMap.inclusion A.inside) x p).range =
          Subgroup.closure
            ({g | ∃ (c : ConnectedComponents T.carrier)
              (γ : FundamentalGroup
                (connectedComponentComplex T.complex c).space (anchors c)),
              transportedMap (componentToAmbient T c)
                (anchors c) (connectors c) γ = g} ∪ loopSet L)

end RauzyN4.OrdinarySourceGoal

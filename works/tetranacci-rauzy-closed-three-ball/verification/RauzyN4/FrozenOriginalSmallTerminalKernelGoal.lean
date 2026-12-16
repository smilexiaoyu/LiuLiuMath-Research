import RauzyN4.FrozenOriginalSmallSourceKernelGoal
import RauzyN4.FrozenOrdinarySourceGoal

/-! Independent actual small-core-to-terminal statement in the same kernel.

Only the initial finite core is small.  The complete mixed surgery occurs
in the fixed original open side intersected with O.  Terminal component
maps are the literal inclusions, with one produced actual anchor and path
per component.  Neither a trace, terminal, generation equation, factor
map to the kernel, nor factor injectivity is supplied as an input.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalSmallTerminalKernelGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction MixedTraceComponentSources

set_option autoImplicit false
set_option Elab.async false

def FrozenOriginalSmallTerminalKernelGoal : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ p : ↥(closedSide inside ∩ O),
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (C : MultiCoreIn (openSide inside ∩ O)), IsConnected C.carrier →
      (∀ z : C.carrier, dist (z : Space3) (p : Space3) < δ) →
    ∀ (x : C.carrier) (a : ↥(openSide inside ∩ O))
      (β : Path a (ContinuousMap.inclusion C.inside x)),
    ∃ (n : ℕ) (T : MultiCoreIn (openSide inside ∩ O))
      (anchors : ∀ c : ConnectedComponents T.carrier,
        (connectedComponentComplex T.complex c).space)
      (connectors : ∀ c : ConnectedComponents T.carrier,
        Path a (componentToAmbient T c (anchors c)))
      (L : List (FundamentalGroup ↥(openSide inside ∩ O) a))
      (φ : ∀ c : ConnectedComponents T.carrier,
        FundamentalGroup (connectedComponentComplex T.complex c).space (anchors c) →*
          localKernel inside O a),
      ActualMixedTrace C T n ∧
      SupplementedTrace a C T n L ∧
      BiIncompressible (by simp) T ∧
      n + cost T ≤ cost C ∧
      L.length ≤ n ∧ L.length + cost T ≤ cost C ∧
      (transportedMap (ContinuousMap.inclusion C.inside) x β).range ≤
        localKernel inside O a ∧
      (transportedMap (ContinuousMap.inclusion C.inside) x β).range =
        Subgroup.closure
          ({g | ∃ (c : ConnectedComponents T.carrier)
            (γ : FundamentalGroup (connectedComponentComplex T.complex c).space (anchors c)),
            transportedMap (componentToAmbient T c) (anchors c) (connectors c) γ = g} ∪
            loopSet L) ∧
      (∀ c, (localKernel inside O a).subtype.comp (φ c) =
        transportedMap (componentToAmbient T c) (anchors c) (connectors c)) ∧
      (∀ c, Function.Injective (φ c)) ∧
      ∀ g ∈ L, g ∈ localKernel inside O a ∧
        ∃ (current next : MultiCoreIn (openSide inside ∩ O)),
          ActualComponentMixedStep next current ∧ ActualStepLoop next current a g

end RauzyN4.OriginalSmallTerminalKernelGoal

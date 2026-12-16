import RauzyN4.FrozenOriginalKernelCoverageGoal

/-! Literal terminal coverage targets for the same original kernel.

The geometric input to the coverage goal is only the original local open
set, a positive scale and a finite subset of its original kernel. The
finite source cores, whole-source nullhomotopies, actual mixed traces,
terminal factor embeddings, supplementary loops and ordinary coverage are
all outputs. A terminal may leave its initial small ball while staying in
the same original ambient open set.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelTerminalCoverageGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction MixedTraceComponentSources

set_option autoImplicit false
set_option Elab.async false

/-- An actual terminal reconstruction of one specified original source.
Every group homomorphism is tied to its literal original inclusion and
recorded actual connector. The entire initial image is reconstructed as
an ordinary subgroup inside the unchanged original kernel. -/
structure ActualNullCoreTerminalData
    (inside : Bool) (O : Set Space3) (a : ↥(openSide inside ∩ O))
    (C : MultiCoreIn (openSide inside ∩ O)) (x : C.carrier)
    (β : Path a (ContinuousMap.inclusion C.inside x)) where
  steps : ℕ
  terminal : MultiCoreIn (openSide inside ∩ O)
  anchors : ∀ c : ConnectedComponents terminal.carrier,
    (connectedComponentComplex terminal.complex c).space
  connectors : ∀ c : ConnectedComponents terminal.carrier,
    Path a (componentToAmbient terminal c (anchors c))
  loops : List (FundamentalGroup ↥(openSide inside ∩ O) a)
  factor : ∀ c : ConnectedComponents terminal.carrier,
    FundamentalGroup (connectedComponentComplex terminal.complex c).space (anchors c) →*
      localKernel inside O a
  source : FundamentalGroup C.carrier x →* localKernel inside O a
  trace : ActualMixedTrace C terminal steps
  supplement : SupplementedTrace a C terminal steps loops
  incompressible : BiIncompressible (by simp) terminal
  cost_bound : steps + cost terminal ≤ cost C
  loop_count : loops.length ≤ steps
  loop_cost : loops.length + cost terminal ≤ cost C
  source_actual : (localKernel inside O a).subtype.comp source =
    transportedMap (ContinuousMap.inclusion C.inside) x β
  ambient_source_range :
    (transportedMap (ContinuousMap.inclusion C.inside) x β).range =
      Subgroup.closure
        ({g | ∃ (c : ConnectedComponents terminal.carrier)
          (γ : FundamentalGroup (connectedComponentComplex terminal.complex c).space (anchors c)),
          transportedMap (componentToAmbient terminal c) (anchors c) (connectors c) γ = g} ∪
          loopSet loops)
  factor_actual : ∀ c, (localKernel inside O a).subtype.comp (factor c) =
    transportedMap (componentToAmbient terminal c) (anchors c) (connectors c)
  factor_injective : ∀ c, Function.Injective (factor c)
  loops_in_kernel : ∀ g ∈ loops, g ∈ localKernel inside O a
  loops_origin : ∀ g ∈ loops,
    ∃ (current next : MultiCoreIn (openSide inside ∩ O)),
      ActualComponentMixedStep next current ∧ ActualStepLoop next current a g
  source_range : source.range =
    Subgroup.closure
      ({h | ∃ (c : ConnectedComponents terminal.carrier)
        (γ : FundamentalGroup (connectedComponentComplex terminal.complex c).space (anchors c)),
        factor c γ = h} ∪ {h : localKernel inside O a | h.val ∈ loops})

/-- All actual terminal factor images and actual supplementary loops, viewed
inside the same original kernel. -/
def ActualNullCoreTerminalData.generators
    {inside : Bool} {O : Set Space3} {a : ↥(openSide inside ∩ O)}
    {C : MultiCoreIn (openSide inside ∩ O)} {x : C.carrier}
    {β : Path a (ContinuousMap.inclusion C.inside x)}
    (d : ActualNullCoreTerminalData inside O a C x β) :
    Set (localKernel inside O a) :=
  {h | ∃ (c : ConnectedComponents d.terminal.carrier)
    (γ : FundamentalGroup (connectedComponentComplex d.terminal.complex c).space (d.anchors c)),
    d.factor c γ = h} ∪ {h : localKernel inside O a | h.val ∈ d.loops}

/-- Finite actual terminal reconstructions cover any prescribed finite
subset of the original kernel. Smallness is imposed on the produced
initial sources, and all subsequent stages stay in the original ambient. -/
def FiniteOriginalKernelTerminalCoverage : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ (a : ↥(openSide inside ∩ O)) (ε : ℝ), 0 < ε →
  ∀ S : Finset (localKernel inside O a),
    ∃ (m : ℕ) (C : Fin m → MultiCoreIn (openSide inside ∩ O))
      (centers : Fin m → ↥(closedSide inside ∩ O))
      (anchors : ∀ i, (C i).carrier)
      (connectors : ∀ i, Path a (ContinuousMap.inclusion (C i).inside (anchors i)))
      (d : ∀ i, ActualNullCoreTerminalData inside O a (C i) (anchors i) (connectors i)),
      (∀ i, IsConnected (C i).carrier ∧
        (∀ z : (C i).carrier, dist (z : Space3) (centers i : Space3) < ε) ∧
        ((localInclusion inside O).comp (ContinuousMap.inclusion (C i).inside)).Nullhomotopic) ∧
      ∀ g ∈ S, g ∈ Subgroup.closure {h | ∃ i : Fin m, h ∈ (d i).generators}

/-- Actual terminal generators arising from small initial sources. The
source set includes all actual connector paths and all produced terminal
reconstructions; it is generally infinite. -/
def actualSmallTerminalGenerators
    (inside : Bool) (O : Set Space3) (a : ↥(openSide inside ∩ O)) (ε : ℝ) :
    Set (localKernel inside O a) :=
  {g | ∃ (C : MultiCoreIn (openSide inside ∩ O)), IsConnected C.carrier ∧
    ∃ c : ↥(closedSide inside ∩ O),
      (∀ z : C.carrier, dist (z : Space3) (c : Space3) < ε) ∧
      ((localInclusion inside O).comp (ContinuousMap.inclusion C.inside)).Nullhomotopic ∧
      ∃ (x : C.carrier) (β : Path a (ContinuousMap.inclusion C.inside x))
        (d : ActualNullCoreTerminalData inside O a C x β), g ∈ d.generators}

def AllScaleOriginalKernelTerminalCoverage : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ (a : ↥(openSide inside ∩ O)) (ε : ℝ), 0 < ε →
    Subgroup.closure (actualSmallTerminalGenerators inside O a ε) = ⊤

def FrozenOriginalKernelTerminalCoverageGoal : Prop :=
  FiniteOriginalKernelTerminalCoverage ∧ AllScaleOriginalKernelTerminalCoverage

end RauzyN4.OriginalKernelTerminalCoverageGoal

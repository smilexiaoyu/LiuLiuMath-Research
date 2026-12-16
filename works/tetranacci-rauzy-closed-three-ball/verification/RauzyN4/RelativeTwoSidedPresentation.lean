import RauzyN4.RelativeTwoSidedTermination

/-! Preserve the complete ordinary generating system through actual
relative mixed surgery. Components and handle loops remain in the SAME
closed end U, not just in an auxiliary open neighborhood. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeTwoSidedPresentation
open MixedCoreGoal RelativeInnerCoreGoal RelativeClosedSideGoal RelativeInnerPresentation
open MixedTraceCarriedLoops MixedTraceStepImage MixedTraceNormalReconstruction MixedTraceComponentSources
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V U S:Set E}

structure Result (hdim:Module.finrank ℝ E=3)(S:Set E)(C:MultiCoreIn U)(x:C.carrier) where
  steps:ℕ
  terminal:MultiCoreIn U
  trace:ActualMixedTrace C terminal steps
  root_protected:Protected S terminal
  two_sided:BiIncompressible hdim terminal
  cost_bound:steps+cost terminal≤cost C
  neighborhood:Set E
  neighborhood_open:IsOpen neighborhood
  root_inside:S⊆neighborhood
  same_germ:terminal.carrier∩neighborhood=C.carrier∩neighborhood
  anchors:∀c:ConnectedComponents terminal.carrier,(connectedComponentComplex terminal.complex c).space
  connectors:∀c:ConnectedComponents terminal.carrier,
    Path (Set.inclusion C.inside x) (componentToAmbient terminal c (anchors c))
  loops:List (FundamentalGroup U (Set.inclusion C.inside x))
  supplement:SupplementedTrace (Set.inclusion C.inside x) C terminal steps loops
  loop_count:loops.length ≤ steps
  ordinary_generation:Subgroup.closure
    (generators terminal (Set.inclusion C.inside x) anchors connectors loops)=⊤

theorem produce (h:ClosedSide V U S)(hdim:Module.finrank ℝ E=3)(C:MultiCoreIn U)
    (hc:IsConnected C.carrier)(hP:Protected S C)(x:C.carrier)
    (hs:Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion C.inside) x)) :
    Nonempty (Result hdim S C x) := by
  obtain ⟨n,T,ht,hT,hbi,W,hW,hSW,hg⟩:=
    RelativeTwoSidedTermination.exists_relative_terminal h hdim C hP
  let b:U:=Set.inclusion C.inside x
  obtain ⟨a,p,L,hL,hlen,hrange⟩:=
    OrdinaryTraceReconstruction.from_connected_source_exact b hc x (Path.refl b) ht
  have hs':Function.Surjective (transportedMap (ContinuousMap.inclusion C.inside) x (Path.refl b)):=
    (fundamentalGroupChangeBasepoint (Path.refl b)).surjective.comp hs
  exact ⟨{
    steps := n
    terminal := T
    trace := ht
    root_protected := hT
    two_sided := hbi
    cost_bound := MixedCoreSaturationCertified.actual_trace_length_add_final_le_initial hdim ht
    neighborhood := W
    neighborhood_open := hW
    root_inside := hSW
    same_germ := hg
    anchors := a
    connectors := p
    loops := L
    supplement := hL
    loop_count := hlen
    ordinary_generation := hrange.symm.trans (MonoidHom.range_eq_top.mpr hs') }⟩

theorem relative_budget (hdim:Module.finrank ℝ E=3)(C:MultiCoreIn U)(hP:Protected S C)
    (x:C.carrier)(d:Result hdim S C x) :
    d.steps+(cost d.terminal-ActualBoundaryComplexity.pieceCost S)≤
      cost C-ActualBoundaryComplexity.pieceCost S ∧
    d.loops.length+(cost d.terminal-ActualBoundaryComplexity.pieceCost S)≤
      cost C-ActualBoundaryComplexity.pieceCost S := by
  have ht:=RelativeProtectedCost.relative_steps_budget S C d.terminal hP d.root_protected _ d.cost_bound
  have hl:=d.loop_count
  exact ⟨ht,by omega⟩

end RauzyN4.RelativeTwoSidedPresentation

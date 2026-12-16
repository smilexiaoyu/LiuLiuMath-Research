import RauzyN4.RetainedRelativeInnerTermination

/-! Upgrade the existing exact reconstruction output, keeping the SAME
terminal, connectors and at most one supplemental loop per genuine step.
The new datum is retention of every chosen original filling. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RetainedInnerPresentation
open MixedCoreGoal RelativeInnerCoreGoal RelativeInnerPresentation
open MixedTraceCarriedLoops MixedTraceStepImage MixedTraceNormalReconstruction MixedTraceComponentSources
open BoundaryDeletionRetention
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{U:Set E}

structure RetainedResult (S:Set E)(C:MultiCoreIn U)(x:C.carrier) extends Result S C x where
  retention:Retains C.carrier terminal.carrier

theorem produce (hdim:Module.finrank ℝ E=3)(S:Set E)(C:MultiCoreIn U)
    (hc:IsConnected C.carrier)(he:C.carrier=U)(hS:Protected S C)(x:C.carrier) :
    Nonempty (RetainedResult S C x) := by
  obtain ⟨n,T,ht,hret,hST,hI,V,hV,hSV,hg⟩:=
    RetainedRelativeInnerTermination.exists_retained_terminal hdim S C hS
  let b:U:=Set.inclusion C.inside x
  obtain ⟨a,p,L,hL,hlen,hrange⟩:=
    OrdinaryTraceReconstruction.from_connected_source_exact b hc x (Path.refl b) ht
  have hs:Function.Surjective (transportedMap (ContinuousMap.inclusion C.inside) x (Path.refl b)):=
    (fundamentalGroupChangeBasepoint (Path.refl b)).surjective.comp
      (inclusion_surjective_of_equal_carrier he C.inside x)
  refine ⟨{
    steps := n
    terminal := T
    trace := ht
    subset_initial := hret.1
    root_protected := hST
    inner := hI
    cost_bound := MixedCoreSaturationCertified.actual_trace_length_add_final_le_initial hdim ht
    neighborhood := V
    neighborhood_open := hV
    root_inside := hSV
    same_germ := hg
    anchors := a
    connectors := p
    loops := L
    supplement := hL
    loop_count := hlen
    retention := hret
    ordinary_generation := ?_ }⟩
  exact hrange.symm.trans (MonoidHom.range_eq_top.mpr hs)


end RauzyN4.RetainedInnerPresentation

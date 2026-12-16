import RauzyN4.RelativeInnerTermination

/-! The entire closed original source, not just its marked component, is
reconstructed from the inward-incompressible terminal components and the
actual finitely many restored-handle loops. No free-product injectivity is
asserted. All paths and loops live in the SAME prescribed carrier U. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeInnerPresentation
open MixedCoreGoal RelativeInnerCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction MixedTraceComponentSources
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U:Set E}

def generators (T:MultiCoreIn U)(b:U)
    (a:∀c:ConnectedComponents T.carrier,(connectedComponentComplex T.complex c).space)
    (p:∀c:ConnectedComponents T.carrier,Path b (componentToAmbient T c (a c)))
    (L:List (FundamentalGroup U b)) : Set (FundamentalGroup U b):=
  {g | ∃(c:ConnectedComponents T.carrier)
    (v:FundamentalGroup (connectedComponentComplex T.complex c).space (a c)),
      transportedMap (componentToAmbient T c) (a c) (p c) v=g} ∪ loopSet L

structure Result (S:Set E)(C:MultiCoreIn U)(x:C.carrier) where
  steps:ℕ
  terminal:MultiCoreIn U
  trace:ActualMixedTrace C terminal steps
  subset_initial:terminal.carrier⊆C.carrier
  root_protected:Protected S terminal
  inner:InnerIncompressible terminal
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

theorem inclusion_surjective_of_equal_carrier {A B: Set E}(he:A=B)(hAB:A⊆B)(a:A) :
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hAB) a) := by
  let e:A≃ₜB:=Homeomorph.setCongr he
  exact (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
    e.symm.toHomotopyEquiv (ContinuousMap.inclusion hAB) (fun x=>Subtype.ext rfl) a).2

theorem produce (hdim:Module.finrank ℝ E=3)(S:Set E)(C:MultiCoreIn U)
    (hc:IsConnected C.carrier)(he:C.carrier=U)(hS:Protected S C)(x:C.carrier) :
    Nonempty (Result S C x) := by
  obtain ⟨n,T,ht,hTC,hST,hI,V,hV,hSV,hg⟩:=
    RelativeInnerTermination.exists_relative_terminal hdim S C hS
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
    subset_initial := hTC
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
    ordinary_generation := ?_ }⟩
  exact hrange.symm.trans (MonoidHom.range_eq_top.mpr hs)

theorem total_loop_cost (S:Set E)(C:MultiCoreIn U)(x:C.carrier)(d:Result S C x) :
    d.loops.length+cost d.terminal≤cost C := by
  have h:=d.cost_bound
  have hh:=d.loop_count
  omega

theorem surjective_image_generates {G H:Type*}[Group G][Group H]
    (q:G→*H)(hq:Function.Surjective q)(A:Set G)(hA:Subgroup.closure A=⊤) :
    Subgroup.closure (q '' A)=⊤ := by
  rw [←MonoidHom.map_closure,hA]
  exact Subgroup.map_top_of_surjective q hq

end RauzyN4.RelativeInnerPresentation

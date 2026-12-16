import RauzyN4.FrozenOriginalKernelTerminalCoverageGoal
import RauzyN4.OrdinaryTraceReconstruction

/-! A genuine whole-source nullhomotopy in the unchanged closed side
propagates through the actual mixed reconstruction in the unchanged open
side. The terminal can leave the initial small neighborhood. Its entire
factor groups still embed in the same original kernel, and the ordinary
reconstruction equality holds inside that kernel itself.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalKernelNullCoreTerminal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open OriginalKernelTerminalCoverageGoal
open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction MixedTraceComponentSources

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The nullhomotopy is geometric data for the specified source, rather
than a generation or injectivity hypothesis. The finite kernel coverage
producer below obtains this data from an actual compact nullhomotopy and
an actual finite PL neighborhood. -/
theorem original_null_source_terminal
    (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (a : ↥(openSide inside ∩ O))
    (C : MultiCoreIn (openSide inside ∩ O)) (hC : IsConnected C.carrier)
    (hn : ((localInclusion inside O).comp (ContinuousMap.inclusion C.inside)).Nullhomotopic)
    (x : C.carrier) (β : Path a (ContinuousMap.inclusion C.inside x)) :
    Nonempty (ActualNullCoreTerminalData inside O a C x β) := by
  have hside : IsOpen (openSide inside) := by
    cases inside
    · exact euclideanOutside_isOpen
    · exact euclideanInside_isOpen
  have hA : IsOpen (openSide inside ∩ O) := hside.inter hO
  obtain ⟨n, T, htrace, hterminal, hcost⟩ :=
    MixedCoreSaturationCertified.original_frozen_goal
      (openSide inside ∩ O) hA (by simp) C
  obtain ⟨anchors, connectors, L, hsupplement, hlen, himage⟩ :=
    OrdinaryTraceReconstruction.from_connected_source_exact a hC x β htrace
  let σ : FundamentalGroup C.carrier x →* localKernel inside O a :=
    SameKernelIntegralBoundary.sourceToKernel (ContinuousMap.inclusion C.inside)
      (localInclusion inside O) hn x a β
  have hσactual : (localKernel inside O a).subtype.comp σ =
      transportedMap (ContinuousMap.inclusion C.inside) x β := rfl
  have hsource : (transportedMap (ContinuousMap.inclusion C.inside) x β).range ≤
      localKernel inside O a := by
    rw [← hσactual]
    rintro g ⟨z, rfl⟩
    exact (σ z).property
  have hcomponent (c : ConnectedComponents T.carrier)
      (γ : FundamentalGroup (connectedComponentComplex T.complex c).space (anchors c)) :
      transportedMap (componentToAmbient T c) (anchors c) (connectors c) γ ∈
        localKernel inside O a := by
    apply hsource
    rw [himage]
    exact Subgroup.subset_closure (Or.inl ⟨c, γ, rfl⟩)
  let φ : ∀ c : ConnectedComponents T.carrier,
      FundamentalGroup (connectedComponentComplex T.complex c).space (anchors c) →*
        localKernel inside O a := fun c =>
    (transportedMap (componentToAmbient T c) (anchors c) (connectors c)).codRestrict
      (localKernel inside O a) (hcomponent c)
  have hL : ∀ g ∈ L, g ∈ localKernel inside O a := by
    intro g hg
    apply hsource
    rw [himage]
    exact Subgroup.subset_closure (Or.inr hg)
  let Q : Subgroup (localKernel inside O a) :=
    Subgroup.closure
      ({h | ∃ (c : ConnectedComponents T.carrier)
        (γ : FundamentalGroup (connectedComponentComplex T.complex c).space (anchors c)),
        φ c γ = h} ∪ {h : localKernel inside O a | h.val ∈ L})
  have hQambient :
      Subgroup.closure
        ({g | ∃ (c : ConnectedComponents T.carrier)
          (γ : FundamentalGroup (connectedComponentComplex T.complex c).space (anchors c)),
          transportedMap (componentToAmbient T c) (anchors c) (connectors c) γ = g} ∪
          loopSet L) ≤ Q.map (localKernel inside O a).subtype := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases hg with ⟨c, γ, rfl⟩ | hg
    · exact ⟨φ c γ, Subgroup.subset_closure (Or.inl ⟨c, γ, rfl⟩), rfl⟩
    · exact ⟨⟨g, hL g hg⟩, Subgroup.subset_closure (Or.inr hg), rfl⟩
  have hσQ : σ.range = Q := by
    apply le_antisymm
    · rintro g ⟨γ, rfl⟩
      have hγ : transportedMap (ContinuousMap.inclusion C.inside) x β γ ∈
          Subgroup.closure
            ({g | ∃ (c : ConnectedComponents T.carrier)
              (z : FundamentalGroup (connectedComponentComplex T.complex c).space (anchors c)),
              transportedMap (componentToAmbient T c) (anchors c) (connectors c) z = g} ∪
              loopSet L) := by
        rw [← himage]
        exact ⟨γ, rfl⟩
      obtain ⟨z, hz, hzg⟩ := hQambient hγ
      have he : z = σ γ := Subtype.ext hzg
      exact he ▸ hz
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      have hamb : g.val ∈ (transportedMap (ContinuousMap.inclusion C.inside) x β).range := by
        rw [himage]
        rcases hg with ⟨c, γ, rfl⟩ | hg
        · exact Subgroup.subset_closure (Or.inl ⟨c, γ, rfl⟩)
        · exact Subgroup.subset_closure (Or.inr hg)
      obtain ⟨γ, hγ⟩ := hamb
      exact ⟨γ, Subtype.ext hγ⟩
  refine ⟨{
    steps := n
    terminal := T
    anchors := anchors
    connectors := connectors
    loops := L
    factor := φ
    source := σ
    trace := htrace
    supplement := hsupplement
    incompressible := hterminal
    cost_bound := hcost
    loop_count := hlen
    loop_cost := by omega
    source_actual := hσactual
    ambient_source_range := himage
    factor_actual := ?_
    factor_injective := ?_
    loops_in_kernel := hL
    loops_origin := ?_
    source_range := hσQ }⟩
  · intro c
    rfl
  · intro c
    have hi : Function.Injective
        (transportedMap (componentToAmbient T c) (anchors c) (connectors c)) :=
      (fundamentalGroupChangeBasepoint (connectors c)).injective.comp
        (ActualTerminalAmbientInjectivity.component_injective
          (by simp) hA T hterminal c (anchors c))
    intro u v huv
    apply hi
    exact congrArg (fun z : localKernel inside O a => z.val) huv
  · intro g hg
    exact hsupplement.actual_origin g hg

end RauzyN4.OriginalKernelNullCoreTerminal

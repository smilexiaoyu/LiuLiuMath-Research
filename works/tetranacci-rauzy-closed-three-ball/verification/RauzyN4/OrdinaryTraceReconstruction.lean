import RauzyN4.OrdinaryMixedStep

/-! Exact ordinary source images along the entire actual mixed trace.

Every terminal component has one fixed point and one coordinated ambient
connector. The supplementary list is the existing geometric SupplementedTrace
list, with its actual origins and length bound. The equality is in the
unchanged ambient fundamental group and uses ordinary subgroup closure.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OrdinaryTraceReconstruction

open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction MixedTraceComponentSources
open OrdinaryBasedImage OrdinaryComponentMarking
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

/-- Given an initial fixed component marking, all later markings and the
finite supplementary list are produced from this very actual trace. -/
theorem from_actual_trace (b : U) {A T : MultiCoreIn U} {n : ℕ}
    (h : ActualMixedTrace A T n) (M : ComponentMarking A b) :
    ∃ (N : ComponentMarking T b) (L : List (FundamentalGroup U b)),
      SupplementedTrace b A T n L ∧
      M.group = Subgroup.closure (N.loops ∪ loopSet L) := by
  induction h with
  | refl C =>
    refine ⟨M, [], SupplementedTrace.refl C, ?_⟩
    simp only [loopSet_nil, union_empty]
    rfl
  | @cons A B T n hs ht ih =>
    obtain ⟨K, L, hlen, horigin, hstep⟩ :=
      OrdinaryMixedStep.actual_step_supplement hs b M
    obtain ⟨N, R, htrace, htail⟩ := ih K
    refine ⟨N, L ++ R, SupplementedTrace.cons hs hlen horigin htrace, ?_⟩
    calc
      M.group = Subgroup.closure (K.loops ∪ loopSet L) := hstep
      _ = Subgroup.closure ((N.loops ∪ loopSet R) ∪ loopSet L) :=
        OrdinaryBasedImage.closure_union_congr_right htail (loopSet L)
      _ = Subgroup.closure (N.loops ∪ loopSet (L ++ R)) := by
        rw [loopSet_append]
        congr 1
        ext g
        simp only [mem_union]
        tauto

/-- The raw original source map and all actual terminal maps are visible.
Only connectedness of the original finite carrier and its given actual
ambient connector are assumed; the ambient space need not be connected. -/
theorem from_connected_source_exact
    (b : U) {A T : MultiCoreIn U} {n : ℕ}
    (hA : IsConnected A.carrier) (x : A.carrier)
    (p : Path b (ContinuousMap.inclusion A.inside x))
    (h : ActualMixedTrace A T n) :
    ∃ (anchors : ∀ c : ConnectedComponents T.carrier,
        (connectedComponentComplex T.complex c).space)
      (connectors : ∀ c : ConnectedComponents T.carrier,
        Path b (componentToAmbient T c (anchors c)))
      (L : List (FundamentalGroup U b)),
      SupplementedTrace b A T n L ∧ L.length ≤ n ∧
      (transportedMap (ContinuousMap.inclusion A.inside) x p).range =
        Subgroup.closure
          ({g | ∃ (c : ConnectedComponents T.carrier)
            (γ : FundamentalGroup (connectedComponentComplex T.complex c).space (anchors c)),
            transportedMap (componentToAmbient T c) (anchors c) (connectors c) γ = g} ∪
            loopSet L) := by
  obtain ⟨M, hM⟩ := exists_marking_of_connected A b hA x p
  obtain ⟨N, L, htrace, himage⟩ := from_actual_trace b h M
  refine ⟨fun c => (N c).point, fun c => (N c).connector,
    L, htrace, htrace.length_le, ?_⟩
  change (transportedMap (ContinuousMap.inclusion A.inside) x p).range =
    Subgroup.closure (N.loops ∪ loopSet L)
  exact hM.symm.trans himage

end RauzyN4.OrdinaryTraceReconstruction

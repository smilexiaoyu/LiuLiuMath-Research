import RauzyN4.BingInheritedChartSearch
import RauzyN4.BingInheritedChartActual
import RauzyN4.BingPrepaidRayHistory
import RauzyN4.BingAmbientLimit

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap

namespace RauzyN4.BingBoundaryPointBuffer

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingFiniteGeometricHistory (reachesDepth meets_every_boundary_point)
open BingInheritedChart (Chart Node Candidate terminal attempt run_of_retained_depths)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- Recurrent hits and uniform convergence of the inverses force the
limiting preimage of every point of the closure of the marks onto the
model sphere. The stage of a hit may depend on the mark and on the
tolerance. No forward convergence is needed. -/
theorem inverse_limit_on_closed_marks (H : ℕ → E ≃ₜ E) {V : E → E}
    (lim : TendstoUniformly (fun n x => (H n).symm x) V atTop)
    {marks : Set E}
    (hits : ∀ p ∈ marks, ∀ ε > (0 : ℝ), ∃ᶠ n in atTop, ∃ v ∈ A, dist (H n v) p < ε) :
    MapsTo V (closure marks) A := by
  have hV : Continuous V := lim.continuous
    (Eventually.of_forall (fun n : ℕ => (H n).symm.continuous)).frequently
  have closed : IsClosed A := isClosed_sphere
  apply closure_minimal _ (closed.preimage hV)
  intro p hp
  apply closed.closure_eq.subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp (hV.continuousAt (x := p)) (ε/2) (half_pos hε)
  obtain ⟨n,⟨v,hv,hvp⟩,small⟩ :=
    ((hits p hp δ hδ).and_eventually (Metric.tendstoUniformly_iff.mp lim (ε/2) (half_pos hε))).exists
  have back : dist (V (H n v)) v < ε/2 := by simpa only [(H n).symm_apply_apply] using small (H n v)
  refine ⟨v,hv,?_⟩
  calc
    dist (V p) v ≤ dist (V p) (V (H n v)) + dist (V (H n v)) v := dist_triangle _ _ _
    _ < ε/2 + ε/2 := add_lt_add ((dist_comm _ _).trans_lt (near hvp)) back
    _ = ε := add_halves ε

/-- For every unboundedly increasing selection of actual terminals, if
the inverses have a uniform limit, it takes the whole fixed-word boundary
into the model unit sphere. -/
theorem actual_inverse_limit_on_boundary {a : E} {W : C(unitInterval × S2,E)}
    {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    (hz : Tendsto b atTop (𝓝 0)) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (H : ∀ n, Chart (terminal s (k n))) {V : E → E}
    (lim : TendstoUniformly (fun n p => (H n).map.symm p) V atTop) :
    MapsTo V fixedWordBoundary A := by
  apply (inverse_limit_on_closed_marks (fun n => (H n).map) lim (marks := fixedWordBoundary) ?_).mono_left
    subset_closure
  intro p hp ε he
  apply ((hz.comp hk).eventually_lt_const he).frequently.mono
  intro n hn
  obtain ⟨v,hv,hd⟩ := meets_every_boundary_point s (k n) (H n).map (H n).image p hp
  exact ⟨v,hv,hd.trans hn⟩

/-- Any finite candidate menu whose common buffer contains even one
actual boundary point misses a finite depth under a positive summable
budget. The initial chart and terminal index are arbitrary. -/
theorem menu_misses_depth_at_boundary_point {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    (hz : Tendsto b atTop (𝓝 0)) {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (hs : Summable e)
    {κ : Type*} {size : ℕ → ℕ} {B : Set E} {p : E} (hp : p ∈ fixedWordBoundary)
    (hb : p ∈ B) (u₀ : Node (terminal s) κ)
    (menu : (n : ℕ) → (u : Node (terminal s) κ) → Fin (size n) → Option (Candidate u (e n) B)) :
    ∃ l, ¬ reachesDepth (attempt menu) l 0 u₀ := by
  classical
  by_contra! all
  obtain ⟨u,_,hi,_,back,_,fix⟩ := run_of_retained_depths menu u₀ all he
  let H (n : ℕ) := (u n).chart
  obtain ⟨V,hV,_⟩ := BingAmbientLimit.exists_uniformLimit_of_summable_dist
    (fun n z => (H n).map.symm z) e hs back
  have onA := actual_inverse_limit_on_boundary s hz hi.tendsto_atTop H hV hp
  have seq : (fun n => (H n).map.symm p) = fun _ : ℕ => u₀.chart.map.symm p :=
    funext fun n => fix n hb
  have limitAt := hV.tendsto_at p
  change Tendsto (fun n => (H n).map.symm p) atTop (𝓝 (V p)) at limitAt
  rw [seq] at limitAt
  have value : V p = u₀.chart.map.symm p := tendsto_nhds_unique limitAt tendsto_const_nhds
  have hpA : u₀.chart.map.symm p ∈ A := value ▸ onA
  have hpT : p ∈ terminal s u₀.index :=
    u₀.chart.image.subset ⟨_,hpA,u₀.chart.map.apply_symm_apply p⟩
  have outside : fixedWordBoundary ⊆ euclideanInsideᶜ := by
    rw [fixedWordBoundary_eq_embedding_range,boundaryEmbedding_range,←euclideanOutside_union_boundary]
    exact subset_union_right
  exact outside hp ((BingPrepaidRayHistory.ordered_inside_prepaid_sets ha s).inside _ hpT)

end RauzyN4.BingBoundaryPointBuffer

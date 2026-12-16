import RauzyN4.BingBoundaryPointBuffer

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap

namespace RauzyN4.BingInheritedInverseReserve

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingFiniteGeometricHistory (reachesDepth)
open BingInheritedChart (Chart Node Candidate terminal attempt run_of_retained_depths)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- At each actual boundary point the radial distance of its present
preimage from the unit sphere must fit in the entire remaining inverse
motion, even when subsequent steps use other buffers. -/
theorem actual_remaining_inverse_cost {a : E} {W : C(unitInterval × S2,E)}
    {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    (hz : Tendsto b atTop (𝓝 0)) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (H : ∀ n, Chart (terminal s (k n))) {e : ℕ → ℝ} (he : Summable e)
    (step : ∀ n z, dist ((H n).map.symm z) ((H (n+1)).map.symm z) ≤ e n)
    (n : ℕ) {p : E} (hp : p ∈ fixedWordBoundary) :
    |dist ((H n).map.symm p) 0 - 1| ≤ ∑' j, e (n+j) := by
  obtain ⟨V,hV,_⟩ := BingAmbientLimit.exists_uniformLimit_of_summable_dist
    (fun j z => (H j).map.symm z) e he step
  have onA : dist (V p) (0 : E) = 1 :=
    BingBoundaryPointBuffer.actual_inverse_limit_on_boundary s hz hk H hV hp
  have bound := dist_le_tsum_of_dist_le_of_tendsto e (fun j => step j p) he (hV.tendsto_at p) n
  exact (onA ▸ abs_dist_sub_le ((H n).map.symm p) (V p) (0 : E)).trans bound

/-- The initial inverse location of any actual boundary point incurs a
strictly positive cost for any inside terminal and any chart of it. -/
theorem actual_inside_radial_gap {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    (k : ℕ) (H : Chart (terminal s k)) {p : E} (hp : p ∈ fixedWordBoundary) :
    0 < |dist (H.map.symm p) 0 - 1| := by
  apply abs_pos.mpr
  intro hz
  have hpA : H.map.symm p ∈ A := sub_eq_zero.mp hz
  have inside := (BingPrepaidRayHistory.ordered_inside_prepaid_sets ha s).inside k
    (H.image.subset ⟨_,hpA,H.map.apply_symm_apply p⟩)
  have guarded : fixedWordBoundary ⊆ euclideanInsideᶜ := by
    rw [fixedWordBoundary_eq_embedding_range,boundaryEmbedding_range,←euclideanOutside_union_boundary]
    exact subset_union_right
  exact guarded hp inside

/-- Starting with any fixed first node, any inside-supported first update
preserves this strictly positive radial cost on the actual boundary.
An arbitrary next finite menu, including with an empty buffer, misses
a finite depth when its whole future budget is smaller than this cost. -/
theorem first_inside_step_has_reserve {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    (hz : Tendsto b atTop (𝓝 0)) {κ : Type*} (u₀ : Node (terminal s) κ)
    {p : E} (hp : p ∈ fixedWordBoundary) :
    let δ := |dist (u₀.chart.map.symm p) 0 - 1|
    0 < δ ∧ ∀ α > (0 : ℝ), ∀ c : Candidate u₀ α euclideanInsideᶜ,
      ∀ (e : ℕ → ℝ), (∀ n, 0 < e n) → Summable e → (∑' j, e j) < δ →
      ∀ {size : ℕ → ℕ} {B : Set E}
        (menu : (n : ℕ) → (u : Node (terminal s) κ) → Fin (size n) → Option (Candidate u (e n) B)),
        ∃ l, ¬ reachesDepth (attempt menu) l 0 c.next := by
  classical
  refine ⟨actual_inside_radial_gap ha s u₀.index u₀.chart hp,?_⟩
  intro α hα c e positive sum small size B menu
  by_contra! all
  obtain ⟨u,root,hi,_,back,_,_⟩ := run_of_retained_depths menu c.next all positive
  let H (n : ℕ) := (u n).chart
  have cost := actual_remaining_inverse_cost s hz hi.tendsto_atTop H sum back 0 hp
  change |dist ((u 0).chart.map.symm p) 0 - 1| ≤ ∑' j, e (0+j) at cost
  have guarded : fixedWordBoundary ⊆ euclideanInsideᶜ := by
    rw [fixedWordBoundary_eq_embedding_range,boundaryEmbedding_range,←euclideanOutside_union_boundary]
    exact subset_union_right
  rw [root,(c.next_spec hα).2.2.2.2 (guarded hp)] at cost
  exact (not_lt_of_ge (by simpa only [Nat.zero_add] using cost)) small

end RauzyN4.BingInheritedInverseReserve

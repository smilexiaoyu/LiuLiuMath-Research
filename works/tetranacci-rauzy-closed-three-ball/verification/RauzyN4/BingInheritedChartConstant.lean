import RauzyN4.BingInheritedChartActual
import RauzyN4.BingInheritedChartSearch
import RauzyN4.BingPrepaidRayHistory

/-! A single menu follows the actual history indefinitely with a common
finite motion bound. Its cost comes from the fixed compact tile and the
initial inverse chart. Each update is a relative cell surgery. -/

noncomputable section

open Set Metric Filter Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingInheritedChart

open BingRadialSuccessor (E A S2)
open BingClosedCellSuccessor (BoundaryMatching)
open BingTerminalHistory (Frame)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
open BingFiniteGeometricHistory (reachesDepth meets_every_boundary_point)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3400000

theorem compact_inside_of_frontier_inside {U : Set E} (hU : IsCompact U)
    (hfront : frontier U ⊆ euclideanInside) : U ⊆ euclideanInside := by
  have h₁ : closure euclideanOutside ⊆ (frontier U)ᶜ := by
    rw [closureOutside]
    exact compl_subset_compl.mpr hfront
  have h₂ : (frontier U)ᶜ = interior U ∪ Uᶜ := by
    rw [compl_frontier_eq_union_interior,hU.isClosed.isOpen_compl.interior_eq]
  have hd : Disjoint (interior U) Uᶜ :=
    Set.disjoint_left.mpr fun _ hx h => h (interior_subset hx)
  rcases euclideanOutside_isConnected.closure.isPreconnected.subset_or_subset
    isOpen_interior hU.isClosed.isOpen_compl hd (h₁.trans h₂.subset) with h | h
  · exact (closureOutside_not_isCompact (hU.of_isClosed_subset isClosed_closure
      (h.trans interior_subset))).elim
  · rw [closureOutside] at h
    exact compl_subset_compl.mp h

def finMatching {C : Bool → Set E} {S T : Set E} (m : BoundaryMatching C S T) :
    BoundaryMatching (C ∘ finTwoEquiv) S T where
  ball i := m.ball (finTwoEquiv i)
  separated i j h := m.separated (finTwoEquiv.injective.ne h)
  boundary i := m.boundary (finTwoEquiv i)
  boundary_pl i := m.boundary_pl (finTwoEquiv i)
  trace i := m.trace (finTwoEquiv i)
  agree i j h := m.agree _ _ (finTwoEquiv.injective.ne h)
  face_image i j h := m.face_image _ _ (finTwoEquiv.injective.ne h)
  exterior_fixed i := by
    change EqOn (m.boundary (finTwoEquiv i)) id
      (C (finTwoEquiv i) ∩ frontier (⋃ j, C (finTwoEquiv j)))
    rw [finTwoEquiv.surjective.iUnion_comp]
    exact m.exterior_fixed (finTwoEquiv i)
  outside := by
    change S \ (⋃ j, C (finTwoEquiv j)) = T \ (⋃ j, C (finTwoEquiv j))
    rw [finTwoEquiv.surjective.iUnion_comp]
    exact m.outside

private theorem actual_inside_cell_pairs {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1))) (n : ℕ) :
    ∃ cells : Fin 2 → Set E, (∀ i, cells i ⊆ euclideanInside) ∧
      Nonempty (BoundaryMatching cells (terminal s n) (terminal s (n+1))) := by
  obtain ⟨cell,_,_,hOuter,_,_,hMatch⟩ :=
    BingPhysicalTerminalCells.actual_common_terminal_cells_buffered ha s n 1
  let i₀ : Fin (1+1) := ⟨0,by omega⟩
  let i₁ : Fin (1+1) := ⟨1,by omega⟩
  let m := Classical.choice (hMatch i₀ i₁)
  have hCpt : IsCompact (⋃ i, cell i) :=
    isCompact_iUnion fun i => (m.ball i).isPolyhedron.isCompact
  have hh := compact_inside_of_frontier_inside hCpt (by
    rw [hOuter]
    exact (BingPrepaidRayHistory.ordered_inside_prepaid_sets ha s).inside _)
  exact ⟨cell ∘ finTwoEquiv,fun i => (subset_iUnion cell _).trans hh,⟨finMatching m⟩⟩

/-- The exterior of the open actual interior, including the true boundary,
is fixed in the inherited coordinates along this one run. The common
positive cost is finite and the constant series of costs is divergent. -/
theorem actual_constant_cost_menu {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1)))
    (hz : Tendsto b atTop (𝓝 0)) :
    ∃ (d : ℝ) (menu : (n : ℕ) → (u : Node (terminal s) Empty) →
        Fin 1 → Option (Candidate u d euclideanInsideᶜ))
      (u : ℕ → Node (terminal s) Empty),
      0 < d ∧ ¬ Summable (fun _ : ℕ => d) ∧
      (u 0).chart.map = (F 1).chart ∧ (∀ n, (u n).index = n) ∧
      (∀ n, attempt (b := fun _ => d) (size := fun _ => 1) menu n (u n) 0 = some (u (n+1))) ∧
      (∀ l, reachesDepth (attempt (b := fun _ => d) (size := fun _ => 1) menu) l 0 (u 0)) ∧
      (∀ n, (u n).chart.map.symm '' euclideanTile = (F 1).chart.symm '' euclideanTile) ∧
      (∀ n, EqOn (u n).chart.map.symm (F 1).chart.symm euclideanInsideᶜ) ∧
      (∀ n x, dist ((u (n+1)).chart.map x) ((u n).chart.map x) < d ∧
        dist ((u (n+1)).chart.map.symm x) ((u n).chart.map.symm x) < d) ∧
      ∀ p ∈ fixedWordBoundary, ∀ ε > 0, ∀ᶠ n in atTop,
        ∃ x ∈ A, dist ((u n).chart.map x) p < ε := by
  classical
  let u₀ : Node (terminal s) Empty := ⟨0,⟨(F 1).chart,(s 0).sphere_image⟩,Empty.elim,
    fun j => Empty.elim j⟩
  let P := u₀.chart.map.symm '' euclideanTile
  have hP : IsCompact P := euclideanTile_isCompact.image u₀.chart.map.symm.continuous
  let d := max (diam euclideanTile) (diam P) + 1
  have hd : 0 < d := by
    dsimp [d]
    linarith [le_max_left (diam euclideanTile) (diam P),Metric.diam_nonneg (s := euclideanTile)]
  have hnd : ¬ Summable (fun _ : ℕ => d) := by
    intro h
    exact hd.ne' (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)
  choose cells hCells nonemptyMatch using actual_inside_cell_pairs ha s
  let m (n : ℕ) := Classical.choice (nonemptyMatch n)
  have tile (n : ℕ) (i : Fin 2) : cells n i ⊆ euclideanTile := by
    exact (hCells n i).trans (by rw [euclideanInside_eq_interior]; exact interior_subset)
  have mesh (n : ℕ) (i : Fin 2) : diam (cells n i) < d := by
    have h := Metric.diam_mono (tile n i) euclideanTile_isCompact.isBounded
    dsimp [d]
    linarith [le_max_left (diam euclideanTile) (diam P)]
  let Inherited (n : ℕ) (u : Node (terminal s) Empty) :=
    u.index = n ∧ u.chart.map.symm '' euclideanTile = P
  let entry (n : ℕ) (u : Node (terminal s) Empty) (h : Inherited n u) :
      Candidate u d euclideanInsideᶜ := {
    nextIndex := n+1
    later := h.1.trans_lt (Nat.lt_succ_self n)
    count := 2
    cell := cells n
    matching := by rw [h.1]; exact m n
    mesh := mesh n
    inverseMesh := by
      intro i
      have hsub : u.chart.map.symm '' cells n i ⊆ P :=
        (image_mono (tile n i)).trans h.2.subset
      have hh := Metric.diam_mono hsub hP.isBounded
      dsimp [d]
      linarith [le_max_right (diam euclideanTile) (diam P)]
    buffer_clear := compl_subset_compl.mpr (interior_subset.trans (iUnion_subset (hCells n)))
    labelCell := Empty.elim
    label_frontier := fun j => Empty.elim j }
  let menu (n : ℕ) (u : Node (terminal s) Empty) (_ : Fin 1) :
      Option (Candidate u d euclideanInsideᶜ) :=
    if h : Inherited n u then some (entry n u h) else none
  let advance (n : ℕ) (u : {u // Inherited n u}) : {v // Inherited (n+1) v} := by
    let c := entry n u.val u.property
    have guard : euclideanTileᶜ ⊆ euclideanInsideᶜ :=
      compl_subset_compl.mpr (by rw [euclideanInside_eq_interior]; exact interior_subset)
    have hx := ((c.next_spec hd).2.2.2.2.mono guard).image_eq
    rw [c.next.chart.map.symm.image_compl,u.val.chart.map.symm.image_compl,compl_inj_iff] at hx
    exact ⟨c.next,rfl,hx.trans u.property.2⟩
  let U : ∀ n, {u // Inherited n u} :=
    Nat.rec (motive := fun n => {u // Inherited n u}) ⟨u₀,rfl,rfl⟩ advance
  let u (n : ℕ) := (U n).val
  have step (n : ℕ) : attempt (b := fun _ => d) (size := fun _ => 1) menu n (u n) 0 =
      some (u (n+1)) := by
    change (if h : Inherited n (u n) then some (entry n (u n) h) else none).map
      Candidate.next = some (u (n+1))
    rw [dif_pos (U n).property] <;> rfl
  have deep (l n : ℕ) : reachesDepth
      (attempt (b := fun _ => d) (size := fun _ => 1) menu) l n (u n) := by
    induction l generalizing n with
    | zero => trivial
    | succ l ih => exact ⟨0,u (n+1),step n,ih (n+1)⟩
  have move (n : ℕ) := attempt_spec hd (step n)
  have fix (n : ℕ) : EqOn (u n).chart.map.symm (F 1).chart.symm euclideanInsideᶜ := by
    induction n with
    | zero => exact Set.eqOn_refl _ _
    | succ n ih => exact (move n).2.2.2.2.trans ih
  refine ⟨d,menu,u,hd,hnd,rfl,fun n => (U n).property.1,step,fun l => deep l 0,
    fun n => (U n).property.2,fix,fun n x => ⟨(move n).2.1 x,(move n).2.2.1 x⟩,?_⟩
  intro p hp ε hε
  filter_upwards [hz.eventually_lt_const hε] with n hn
  have he : (u n).chart.map '' A = terminal s n := by
    have eq := (u n).chart.image
    exact eq.trans (congrArg (terminal s) (U n).property.1)
  obtain ⟨x,hx,hh⟩ := meets_every_boundary_point s n (u n).chart.map he p hp
  exact ⟨x,hx,hh.trans hn⟩

end RauzyN4.BingInheritedChart

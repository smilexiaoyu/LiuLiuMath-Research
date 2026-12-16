import RauzyN4.BingPhysicalCellTransport
import RauzyN4.BingNestedTerminalFlags
import RauzyN4.BingBisectedTerminalCells

/-! Two fixed physical PL cells carry every terminal in a requested finite
block, with a common moving face. Their union is the actual next solid. -/
noncomputable section
open Set Metric Filter Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingPhysicalTerminalCells
open BingClosedCellSuccessor (BoundaryMatching)
open BingTerminalHistory BingTerminalCollarSelection BingNestedTerminalFlags
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000

private theorem poly {D : Set E} (h : SolidTetrahedron D) : IsHPolytope D := by
  obtain ⟨t,hi,_,rfl⟩ := h
  exact isHPolytope_convexHull_of_affineIndependent t hi

theorem actual_common_terminal_cells_buffered {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1))) (k len : ℕ) :
    let T := fun n => (s n).selected.chosen.stage.terminal
    ∃ (cell : Bool → Set E) (d : ℝ), 0 < d ∧
      frontier (⋃ t, cell t) = T (k+len+1) ∧ IsPLBall 2 (cell false ∩ cell true) ∧
      cthickening d (⋃ i : Fin (len+1), T (k+i.val)) ⊆ interior (⋃ t, cell t) ∧
      ∀ i j : Fin (len+1), Nonempty (BoundaryMatching cell (T (k+i.val)) (T (k+j.val))) := by
  classical
  let T := fun n => (s n).selected.chosen.stage.terminal
  obtain ⟨H,V,hpl,tet,front,nest⟩ := actual_finite_terminal_chart ha s k (len+1)
  let W := V (k+len+1)
  have hW : SolidTetrahedron W := tet _ (by omega) (by omega)
  have hi (n : Fin (len+1)) : SolidTetrahedron (V (k+n.val)) := tet _ (by omega) (by omega)
  obtain ⟨t,ht,hn,htV⟩ := tet k le_rfl (by omega)
  have ball : IsPLBall 3 (V k) := htV.symm ▸ isPLBall_convexHull_of_affineIndependent t ht hn
  obtain ⟨o,ho⟩ := ball.interior_nonempty
  have incl (n : Fin (len+1)) : V (k+n.val) ⊆ interior W := nest _ _ (by omega)
  have hoV (n : Fin (len+1)) : o ∈ interior (V (k+n.val)) := by
    by_cases hz : n.val = 0
    · simpa [hz] using ho
    · exact nest _ _ (show k < k+n.val by omega) (interior_subset ho)
  have hoW : o ∈ interior W := nest _ _ (by omega) (interior_subset ho)
  obtain ⟨model,cover,commonFace,_,matching⟩ :=
    BingBisectedTerminalCells.exists_common_cells_with_window (poly hW) hoW
  let cell := fun i => H.symm '' model i
  have whole : (⋃ i, cell i) = H.symm '' W := by
    change (⋃ i, H.symm '' model i) = _
    rw [← image_iUnion,cover]
  have toSource (n : ℕ) : H.symm '' frontier (V n) = T n := by
    rw [← front n,BingPhysicalCellTransport.cancel_image]
  have traces (i j : Fin (len+1)) :
      Nonempty (BoundaryMatching cell (T (k+i.val)) (T (k+j.val))) := by
    obtain ⟨m⟩ := matching _ _ (poly (hi i)) (poly (hi j)) (incl i) (incl j) (hoV i) (hoV j)
    have result := BingPhysicalCellTransport.push_matching H.symm hpl.homeomorph_symm m
    simpa only [toSource] using result
  have hface : IsPLBall 2 (cell false ∩ cell true) := by
    change IsPLBall 2 (H.symm '' model false ∩ H.symm '' model true)
    rw [← image_inter H.symm.injective]
    exact commonFace.of_isPLHomeomorphOn (hpl.homeomorph_symm.restrict commonFace.isPolyhedron (subset_univ _))
  have tt (i : Fin (len+1)) : T (k+i.val) ⊆ interior (⋃ t, cell t) := by
    rw [whole,← H.symm.image_interior,← toSource (k+i.val)]
    obtain ⟨v,_,_,he⟩ := hi i
    have closed : IsClosed (V (k+i.val)) := he.symm ▸ (v.finite_toSet.isCompact_convexHull ℝ).isClosed
    exact image_mono (closed.frontier_subset.trans (incl i))
  have hc : IsCompact (⋃ i : Fin (len+1), T (k+i.val)) :=
    isCompact_iUnion fun i => (s (k+i.val)).selected.chosen.stage.isPLSphere.isPolyhedron.isCompact
  obtain ⟨d,hd,hbuf⟩ := hc.exists_cthickening_subset_open isOpen_interior (iUnion_subset tt)
  refine ⟨cell,d,hd,?_,hface,hbuf,traces⟩
  rw [whole,← H.symm.image_frontier]
  exact toSource _

theorem actual_common_terminal_cells {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a C b n (F n) (F (n+1))) (k len : ℕ) :
    ∃ cell : Bool → Set E, ∀ i j : Fin (len+1),
      Nonempty (BoundaryMatching cell ((s (k+i.val)).selected.chosen.stage.terminal)
        ((s (k+j.val)).selected.chosen.stage.terminal)) := by
  obtain ⟨cell,_,_,_,_,_,matchAll⟩ := actual_common_terminal_cells_buffered ha s k len
  exact ⟨cell,matchAll⟩

end RauzyN4.BingPhysicalTerminalCells


import RauzyN4.R148ClosedSplitGeometry

/-! Capture of a connected original inner region by a genuine crosscut,
and exact replacement of an equal spatial child by the specified original
Cell record. No cell is presumed to be a disk. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148NestedCellCapture
open R148FiniteJordanProtection R148ProtectedJordanSubdivision
open R148PointSeparatingSubdivision R148CellBridges
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- The supplied original region, not only a marked point, survives on the
left after at most exchanging the names of the two existing children. -/
theorem capture_inside {P : Cell} (S : BinarySplit P) (D : Cell)
    (hDP : D.inside ⊆ P.inside) (havoid : Disjoint D.inside (range S.cut)) :
    ∃ R : BinarySplit P, range R.cut = range S.cut ∧ D.inside ⊆ R.left.inside := by
  have hsub : D.inside ⊆ S.left.inside ∪ S.right.inside := by
    intro x hx
    exact S.residual.subset ⟨hDP hx,fun he => disjoint_left.mp havoid hx he⟩
  rcases D.inside_pathConnected.isConnected.isPreconnected.subset_or_subset
    S.left.inside_open S.right.inside_open S.child_disjoint hsub with h | h
  · exact ⟨S,rfl,h⟩
  · exact ⟨swap S,rfl,h⟩

theorem left_avoids_cut {P : Cell} (S : BinarySplit P) :
    Disjoint S.left.inside (range S.cut) :=
  disjoint_left.mpr (fun x hx hc => (S.residual.symm.subset (Or.inl hx)).2 hc)

theorem cut_in_left_circle {P : Cell} (S : BinarySplit P) :
    range S.cut ⊆ range S.left.circle := S.circle_meet.symm.subset.trans inter_subset_left

theorem left_circle_in_parent_and_cut {P : Cell} (S : BinarySplit P) :
    range S.left.circle ⊆ range P.circle ∪ range S.cut :=
  subset_union_left.trans S.circle_union.subset

/-- Replace an identified child by the EXACT specified original Cell,
including its original circle parametrization. Equality of inside sets
supplies equality of full frontiers and closed sets. -/
def replace_left {P : Cell} (S : BinarySplit P) (D : Cell)
    (he : D.inside = S.left.inside) : BinarySplit P := by
  have hc : D.closed = S.left.closed := congrArg closure he
  have hj : range D.circle = range S.left.circle := by
    rw [←D.inside_frontier,he,S.left.inside_frontier]
  exact {
    left := D, right := S.right, a := S.a, b := S.b, distinct := S.distinct
    cut := S.cut, embedded := S.embedded, carrier_in := S.carrier_in
    interior_in := S.interior_in, parent_meet := S.parent_meet
    child_disjoint := by simpa only [he] using S.child_disjoint
    left_in := by simpa only [he] using S.left_in
    right_in := S.right_in
    residual := by simpa only [he] using S.residual
    closure_union := by simpa only [hc] using S.closure_union
    closure_meet := by simpa only [hc] using S.closure_meet
    circle_union := by simpa only [hj] using S.circle_union
    circle_meet := by simpa only [hj] using S.circle_meet }

@[simp] theorem replace_left_left {P : Cell} (S : BinarySplit P) (D : Cell)
    (he : D.inside = S.left.inside) : (replace_left S D he).left = D := rfl

@[simp] theorem replace_left_right {P : Cell} (S : BinarySplit P) (D : Cell)
    (he : D.inside = S.left.inside) : (replace_left S D he).right = S.right := rfl

@[simp] theorem replace_left_cut {P : Cell} (S : BinarySplit P) (D : Cell)
    (he : D.inside = S.left.inside) : range (replace_left S D he).cut = range S.cut := rfl

end RauzyN4.R148NestedCellCapture

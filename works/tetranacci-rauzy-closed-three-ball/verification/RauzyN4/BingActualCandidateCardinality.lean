import RauzyN4.BingSharedFaceCost
import RauzyN4.BingInheritedChartConstant
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Order.IntermediateValue

/-! Quantify the number of cells required in any relative Candidate, even
if it chooses a different matching, support, or later index. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingActualCandidateCardinality
open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingInheritedChart
open BingSharedFaceCost (markGap)
open BingOriginalDenseMarks BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false

private theorem cover_span {T : Set E} (conn : IsPreconnected T) {n : ℕ} {C : Fin n → Set E}
    (bounded : ∀ i, Bornology.IsBounded (C i)) (cover : T ⊆ ⋃ i, C i)
    {ε : ℝ} (hε : 0 < ε) (mesh : ∀ i, diam (C i) < ε) {x y : E} (hx : x ∈ T) (hy : y ∈ T) :
    dist x y < (n : ℝ) * ε := by
  by_contra! h
  let f : E → ℝ := fun z => dist x z
  have cont : Continuous f := continuous_dist.comp (continuous_const.prodMk continuous_id)
  have levels := conn.intermediate_value hx hy cont.continuousOn
  have point (i : Fin (n+1)) : ∃ z ∈ T, f z = (i.val : ℝ) * ε := by
    apply levels
    change dist x x ≤ (i.val : ℝ) * ε ∧ (i.val : ℝ) * ε ≤ dist x y
    rw [dist_self]
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hε.le,(mul_le_mul_of_nonneg_right hi hε.le).trans h⟩
  choose z hz level using point
  choose w hw using fun i => mem_iUnion.mp (cover (hz i))
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt w (by simp)
  have collide (a b : Fin (n+1)) (lt : a < b) (same : w a = w b) : False := by
    have ha : z a ∈ C (w b) := same ▸ hw a
    have short := (dist_le_diam_of_mem (bounded _) ha (hw b)).trans_lt (mesh (w b))
    have tri := dist_triangle x (z a) (z b)
    change f (z b) ≤ f (z a) + dist (z a) (z b) at tri
    rw [level a,level b] at tri
    have gap : (a.val : ℝ) + 1 ≤ b.val := by
      exact_mod_cast (show a.val+1 ≤ b.val from lt)
    have paid := mul_le_mul_of_nonneg_right gap hε.le
    linarith only [tri,short,paid]
  rcases lt_or_gt_of_ne ne with hij | hji
  · exact collide i j hij eq
  · exact collide j i hji eq.symm

/-- Disjoint actual stages force the cells of every candidate to cover
the old whole sphere. Connectedness realizes all distance levels between
two separated marks, so a cell of small diameter can carry only one of
a family of levels spaced by the budget. -/
theorem actual_candidate_cardinality {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {κ : Type*} {u : Node (terminal s) κ} {ε : ℝ} (hε : 0 < ε)
    {P : Set E} (c : Candidate u ε P) :
    dist (mark 0 : E) (mark 1 : E) - 2 * b u.index < (c.count : ℝ) * ε := by
  let ord := BingPrepaidRayHistory.ordered_inside_prepaid_sets ha s
  have cover : terminal s u.index ⊆ ⋃ i, c.cell i := by
    intro x hx
    by_contra miss
    have stay := c.matching.outside.subset ⟨hx,miss⟩
    exact (ord.separates c.nextIndex).right_subset_compl
      (ord.earlier_in_protection u.index c.nextIndex c.later hx) stay.1
  obtain ⟨x,hx,h₀⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s u.index
    u.chart.map u.chart.image (mark 0) (mark 0).property
  obtain ⟨y,hy,h₁⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s u.index
    u.chart.map u.chart.image (mark 1) (mark 1).property
  have span := cover_span (s u.index).selected.chosen.stage.isPLSphere.isConnected.isPreconnected
    (fun i => (c.matching.ball i).isPolyhedron.isCompact.isBounded) cover hε c.mesh
    (u.chart.image.subset (mem_image_of_mem _ hx)) (u.chart.image.subset (mem_image_of_mem _ hy))
  have tri := dist_triangle (mark 0 : E) (u.chart.map x) (mark 1 : E)
  rw [dist_comm (mark 0 : E) (u.chart.map x)] at tri
  linarith [dist_triangle (u.chart.map x) (u.chart.map y) (mark 1 : E)]

/-- At late stages the small-budget obstruction rules out all candidates
with at most two cells, irrespective of their location or target index. -/
theorem small_candidate_needs_more_than_two {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {κ : Type*} {u : Node (terminal s) κ} (late : b u.index < markGap)
    {ε : ℝ} (hε : 0 < ε) (small : ε ≤ 3 * markGap) {P : Set E} (c : Candidate u ε P) :
    2 < c.count := by
  have size := actual_candidate_cardinality ha s hε c
  by_contra! two
  have hle : (c.count : ℝ) ≤ 2 := by exact_mod_cast two
  have bound := mul_le_mul_of_nonneg_right hle hε.le
  dsimp only [markGap] at late small
  linarith

end RauzyN4.BingActualCandidateCardinality

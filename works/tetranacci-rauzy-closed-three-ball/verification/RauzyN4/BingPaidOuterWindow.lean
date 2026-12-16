import RauzyN4.BingNestedTerminalFlags
import RauzyN4.BingSharedFaceCandidates
import DifferentialGeometry.Analysis.Convex.CompactFrontier

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPaidOuterWindow

open BingRadialSuccessor (E)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

/-- In a Euclidean compact set the frontier already realizes its diameter. -/
theorem diam_le_diam_frontier {K : Set E} (hK : IsCompact K) :
    diam K ≤ diam (frontier K) := by
  let d := diam (frontier K)
  have bounded := hK.isBounded.subset hK.isClosed.frontier_subset
  have allPts (p : E) (h : ∀ z ∈ frontier K, dist z p ≤ d) :
      ∀ z ∈ K, dist z p ≤ d := by
    have sub : K ⊆ closedBall p d :=
      DifferentialGeometry.Analysis.IsCompact.subset_of_frontier_subset_convex_closed
        hK (convex_closedBall p d) isClosed_closedBall (fun z hz => mem_closedBall.mpr (h z hz))
    exact fun _ hz => mem_closedBall.mp (sub hz)
  apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
  intro x hx y hy
  refine allPts y ?_ x hx
  intro z hz
  rw [dist_comm]
  exact allPts z (fun w hw => Metric.dist_le_diam_of_mem bounded hw hz) y hy

/-- An exterior terminal bounds a filled PL ball enclosing the actual tile.
Its entire frontier can be required to lie in any prescribed neighborhood
of the actual boundary. -/
theorem outer_window_frontier_in {U : Set E} (hU : IsOpen U)
    (covers : euclideanBoundary ⊆ U) :
    ∃ W : Set E, IsPLBall 3 W ∧ euclideanTile ⊆ interior W ∧
      frontier W ⊆ U ∧ frontier W ⊆ euclideanOutside := by
  obtain ⟨R, _, hTile⟩ := euclideanTile_isCompact.isBounded.subset_ball_lt 0 (0 : E)
  obtain ⟨a, ha⟩ := Set.nonempty_compl.mpr (isCompact_closedBall (0 : E) R).ne_univ
  have haOut : a ∈ euclideanOutside := by
    rw [euclideanOutside_eq_compl]
    exact fun h => ha (ball_subset_closedBall (hTile h))
  have haB : a ∈ fixedWordBoundaryᶜ := by
    rw [fixedWordBoundary_eq_embedding_range, boundaryEmbedding_range, ← euclideanInside_union_outside]
    exact Or.inr haOut
  have hBT : euclideanBoundary ⊆ euclideanTile := by
    rw [euclideanBoundary_eq_frontier]
    exact euclideanTile_isClosed.frontier_subset
  have hK : IsCompact (range boundaryEmbedding) := isCompact_range boundaryEmbedding.continuous
  obtain ⟨η, hη, hclose⟩ := hK.exists_thickening_subset_open (hU.inter isOpen_ball)
    (show range boundaryEmbedding ⊆ U ∩ ball (0 : E) R by
      rw [boundaryEmbedding_range]
      exact subset_inter covers (hBT.trans hTile))
  obtain ⟨C, F, _, _, ⟨s⟩⟩ := BingTerminalHistory.exists_terminal_history a haB
    (fun _ => η) (fun _ => hη)
  let t := (s 0).chosen.stage
  have close : t.terminal ⊆ U ∩ ball (0 : E) R := by
    intro z hz
    exact hclose (thickening_mono (min_le_left η (F 0).width) _ (t.terminal_subset hz).2)
  have outside : t.terminal ⊆ euclideanOutside := by
    intro z hz
    have hs := (t.terminal_subset hz).1
    rwa [boundaryEmbedding_range, connectedComponentIn_eq_outside haOut] at hs
  obtain ⟨W, hW, fr, _, split, _, _, extConn, _⟩ :=
    t.isPLSphere.exists_isPLBall_complement_components
  have inBall : W ⊆ closedBall (0 : E) R :=
    DifferentialGeometry.Analysis.IsCompact.subset_of_frontier_subset_convex_closed
      hW.isPolyhedron.isCompact (convex_closedBall _ _) isClosed_closedBall
      (by rw [fr]; exact close.trans (inter_subset_right.trans ball_subset_closedBall))
  have aExt : a ∈ Wᶜ := fun h => ha (inBall h)
  have aProtected : a ∈ t.protection := t.protection_contains (Or.inl (F 0).anchored)
  have boundaryIn : range boundaryEmbedding ⊆ interior W := by
    intro z hz
    rcases split.subset (t.separates_protection.left_subset_compl hz) with hin | hext
    · exact hin
    · exact (t.separates_protection.not_mem_connectedComponentIn hz aProtected
        (extConn.isPreconnected.subset_connectedComponentIn hext
          (subset_union_right.trans split.symm.subset) aExt)).elim
  have tileIn := BingNestedTerminalFlags.subset_interior_of_frontier_subset
    euclideanTile_isCompact hW (boundaryEmbedding_range_eq_frontier ▸ boundaryIn)
  exact ⟨W, hW, tileIn, fr.symm ▸ (close.trans inter_subset_left), fr.symm ▸ outside⟩

/-- The same exterior PL enclosure fits the original first budget in both
physical coordinates and the inverse coordinates of the specified root chart. -/
theorem exists_paid_outer_window (H : E ≃ₜ E) :
    ∃ W : Set E, IsPLBall 3 W ∧ euclideanTile ⊆ interior W ∧
      diam W < BingSharedFaceCandidates.firstBudget H ∧
      diam (H.symm '' W) < BingSharedFaceCandidates.firstBudget H := by
  let r : ℝ := 1 / 4
  have hr : 0 < r := by norm_num [r]
  let U := thickening r euclideanTile ∩ H.symm ⁻¹' thickening r (H.symm '' euclideanTile)
  have hU : IsOpen U := isOpen_thickening.inter (isOpen_thickening.preimage H.symm.continuous)
  have cov : euclideanBoundary ⊆ U := by
    intro z hz
    have hzt : z ∈ euclideanTile :=
      euclideanTile_isClosed.frontier_subset (euclideanBoundary_eq_frontier ▸ hz)
    exact ⟨self_subset_thickening hr _ hzt,
      self_subset_thickening hr _ (mem_image_of_mem H.symm hzt)⟩
  obtain ⟨W, hW, inside, front, _⟩ := outer_window_frontier_in hU cov
  have compact := hW.isPolyhedron.isCompact
  have bd {K T : Set E} (hc : IsCompact K) (ht : IsCompact T)
      (h : frontier K ⊆ thickening r T) : diam K ≤ diam T + 2 * r :=
    (diam_le_diam_frontier hc).trans
      ((Metric.diam_mono h ht.isBounded.thickening).trans (Metric.diam_thickening_le _ hr.le))
  have hb := bd compact euclideanTile_isCompact (front.trans inter_subset_left)
  have hi : frontier (H.symm '' W) ⊆ thickening r (H.symm '' euclideanTile) := by
    rw [← H.symm.image_frontier]
    rintro _ ⟨z, hz, rfl⟩
    exact (front hz).2
  have hib := bd (compact.image H.symm.continuous)
    (euclideanTile_isCompact.image H.symm.continuous) hi
  refine ⟨W, hW, inside, ?_, ?_⟩
  · dsimp [BingSharedFaceCandidates.firstBudget]
    dsimp [r] at hb
    linarith [le_max_left (diam euclideanTile) (diam (H.symm '' euclideanTile))]
  · dsimp [BingSharedFaceCandidates.firstBudget]
    dsimp [r] at hib
    linarith [le_max_right (diam euclideanTile) (diam (H.symm '' euclideanTile))]

end RauzyN4.BingPaidOuterWindow

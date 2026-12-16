import RauzyN4.BingWeightedStageCore

noncomputable section
open Set Metric Topology Filter

namespace RauzyN4.BingPrescribedCoreBudget
open BingOriginalSphereRetraction BingActualPairedStage BingWeightedStageCore
open BingGreedyChartChain (chart_solid)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The actual common target and source budget tube, measured in the two
coordinates of the given predecessor. -/
def captureTube {a : E} (s : Stage {a} univ) (α β : ℝ) : Set E :=
  euclideanInside ∩ (thickening α s.carrier ∩ s.chart '' thickening β (closedBall (0:E) 1))

/-- Every captured point of an actual output ball must pass both predecessor
distance tests. The whole carrier lies in the anchored connected component of
the intersection, which is stronger than testing the points separately. -/
theorem capture_in_predecessor_component {a : E} {s t : Stage {a} univ} {α β : ℝ}
    (hf : ∀ x : E, dist (t.chart x) (s.chart x) < α)
    (hi : ∀ y : E, dist (t.chart.symm y) (s.chart.symm y) < β) :
    t.carrier ⊆ connectedComponentIn (captureTube s α β) a := by
  have hsub : t.carrier ⊆ captureTube s α β := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := (chart_solid t).symm.subset hy
    refine ⟨t.inside hy,?_,?_⟩
    · exact mem_thickening_iff.mpr
        ⟨s.chart z,(chart_solid s).subset (mem_image_of_mem s.chart hz),hf z⟩
    · refine ⟨s.chart.symm (t.chart z),mem_thickening_iff.mpr ⟨z,hz,?_⟩,s.chart.apply_symm_apply _⟩
      have h := hi (t.chart z)
      rw [t.chart.symm_apply_apply,dist_comm] at h
      exact h
  have hconn : IsPreconnected t.carrier := (chart_solid t).symm ▸
    (convex_closedBall (0:E) 1).isPreconnected.image t.chart t.chart.continuous.continuousOn
  have ha : a ∈ t.carrier := interior_subset (t.core (mem_singleton a))
  exact hconn.subset_connectedComponentIn ha hsub

theorem capture_for_weak_advance {a : E} {Ω : Set E} {s t : Stage {a} univ} {α β : ℝ}
    (h : WeakAdvance Ω s t α β) {K : Set E} (hK : K ⊆ interior t.carrier) :
    K ⊆ connectedComponentIn (captureTube s α β) a :=
  hK.trans (interior_subset.trans (capture_in_predecessor_component h.2.1 h.2.2.1))

/-- An arbitrary fixed incoming actual ball omits an original internal point
with strictly positive gaps in both of its own coordinates. -/
theorem missing_point_gaps {a : E} (s : Stage {a} univ) :
    ∃ x ∈ euclideanInside,
      0 < infDist x s.carrier ∧ 0 < infDist (s.chart.symm x) (closedBall (0:E) 1) := by
  obtain ⟨y,hy⟩ := range_nonempty e
  have hyU : y ∉ euclideanInside := fun h =>
    actualComplementPair.left_subset_compl h (boundaryEmbedding_range.subset hy)
  have hycl : y ∈ closure euclideanInside := by
    rw [closureInside]
    exact euclideanTile_isCompact.isClosed.frontier_subset (boundaryEmbedding_range_eq_frontier.subset hy)
  obtain ⟨x,hx,hxs⟩ : ∃ x ∈ euclideanInside, x ∉ s.carrier := by
    by_contra! h
    exact hyU (s.inside (closure_minimal h s.pl.isPolyhedron.isClosed hycl))
  have hxc : s.chart.symm x ∉ closedBall (0:E) 1 := fun hh =>
    hxs ((chart_solid s).subset ⟨s.chart.symm x,hh,s.chart.apply_symm_apply _⟩)
  have hn : s.carrier.Nonempty := ⟨a,interior_subset (s.core (mem_singleton a))⟩
  exact ⟨x,hx,(s.pl.isPolyhedron.isClosed.notMem_iff_infDist_pos hn).mp hxs,
    (isClosed_closedBall.notMem_iff_infDist_pos ⟨0,mem_closedBall_self zero_le_one⟩).mp hxc⟩

/-- Both tests persist across a finite actual block with its full cumulative
bill. This includes a second change carried out in the actual first output. -/
theorem capture_after_block {a : E} (s : ℕ → Stage {a} univ) (α β : ℕ → ℝ)
    (hf : ∀ n x, dist ((s (n+1)).chart x) ((s n).chart x) < α n)
    (hi : ∀ n y, dist ((s (n+1)).chart.symm y) ((s n).chart.symm y) < β n)
    (N : ℕ) :
    (s (N+1)).carrier ⊆ connectedComponentIn
      (captureTube (s 0) (∑ n ∈ Finset.range (N+1), α n) (∑ n ∈ Finset.range (N+1), β n)) a := by
  have bill (u : ℕ → E) (b : ℕ → ℝ) (h : ∀ n, dist (u (n+1)) (u n) < b n) :
      ∀ N, dist (u (N+1)) (u 0) < ∑ j ∈ Finset.range (N+1), b j := by
    intro n
    induction n with
    | zero => simpa using h 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (dist_triangle (u (n+1+1)) (u (n+1)) (u 0)).trans_lt (by linarith [h (n+1)])
  exact capture_in_predecessor_component
    (fun x => bill (fun n => (s n).chart x) α (fun n => hf n x) N)
    (fun y => bill (fun n => (s n).chart.symm y) β (fun n => hi n y) N)

/-- Capturing the specified new point is blocked as soon as either finite
total is at most its corresponding original clearance. -/
theorem either_total_blocks_point {a x : E} (s : ℕ → Stage {a} univ) (α β : ℕ → ℝ)
    (hf : ∀ n x, dist ((s (n+1)).chart x) ((s n).chart x) < α n)
    (hi : ∀ n y, dist ((s (n+1)).chart.symm y) ((s n).chart.symm y) < β n)
    (N : ℕ) (h : (∑ n ∈ Finset.range (N+1), α n) ≤ infDist x (s 0).carrier ∨
      (∑ n ∈ Finset.range (N+1), β n) ≤ infDist ((s 0).chart.symm x) (closedBall (0:E) 1)) :
    x ∉ (s (N+1)).carrier := by
  intro hx
  have hh := connectedComponentIn_subset _ _ (capture_after_block s α β hf hi N hx)
  rcases h with h | h
  · obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp hh.2.1
    exact (not_lt_of_ge (h.trans (infDist_le_dist_of_mem hy))) hd
  · obtain ⟨z,hz,he⟩ := hh.2.2
    have hze : z = (s 0).chart.symm x := (s 0).chart.eq_symm_apply.mpr he
    rw [hze] at hz
    obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp hz
    exact (not_lt_of_ge (h.trans (infDist_le_dist_of_mem hy))) hd

end RauzyN4.BingPrescribedCoreBudget


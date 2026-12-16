import RauzyN4.BingProtectedPhysicalMoves

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingProtectedForwardScale
open BingOriginalSphereRetraction BingActualPairedStage BingProtectedPhysicalMoves
open BingNearestOuterAdvance R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

def Gap {a : E} (s : Stage {a} univ) (r : ℝ) : Prop :=
  ∀ q ∈ euclideanTile, infDist q s.carrier < r

/-- Distances in the gap may always be realized on the actual PL frontier. -/
theorem frontier_foot {a q : E} (s : Stage {a} univ) (hq : q ∈ range e) :
    ∃ p : S2, dist (s.chart p.val) q = infDist q s.carrier := by
  have outside : q ∉ s.carrier := fun hm => actualComplementPair.left_subset_compl (s.inside hm)
    (boundaryEmbedding_range.subset hq)
  obtain ⟨x,hx,he,_⟩ := nearest_frontier s.pl.isPolyhedron.isCompact
    ⟨a,interior_subset (s.core (mem_singleton a))⟩ outside
  obtain ⟨p,hp,rfl⟩ := s.boundary.symm.subset hx
  exact ⟨⟨p,hp⟩,he⟩

/-- A finite cover pays for the next whole-tile gap, in addition to the
finely repaired labels. Both requirements are met on the same physical move. -/
theorem reserve_next_gap_with {a : E} (s : Stage {a} univ) (F Q : Finset E) (bd : (Q : Set E) ⊆ range e)
    (good : Stage {a} univ → Prop) {κ : ℝ} (visit : ∀ (T : Finset E), (T : Set E) ⊆ euclideanTile → ∀ ρ > 0,
      ∃ (t : Stage {a} univ) (_m : Move s t F κ), good t ∧ ∀ q ∈ T, infDist q t.carrier < ρ)
    {r : ℝ} (hr : 0 < r) :
    ∀ ζ > 0, ∃ (t : Stage {a} univ) (_m : Move s t F κ),
      good t ∧ Gap t r ∧ ∀ q ∈ Q, infDist q t.carrier < ζ := by
  classical
  have targets : (Q : Set E) ⊆ euclideanTile := bd.trans (boundaryEmbedding_range_eq_frontier.subset.trans
    euclideanTile_isClosed.frontier_subset)
  obtain ⟨D,hD,fd,cover⟩ := euclideanTile_isCompact.finite_cover_balls (show 0 < r/2 by positivity)
  let T := fd.toFinset
  have hT : (T : Set E) ⊆ euclideanTile := by simpa [T] using hD
  intro ζ hζ
  obtain ⟨t,m,hg,hit⟩ := visit (T ∪ Q) (by simpa only [Finset.coe_union] using union_subset hT targets)
    (min (r/2) ζ) (lt_min (half_pos hr) hζ)
  refine ⟨t,m,hg,?_,fun q hq => (hit q (Finset.mem_union_right _ hq)).trans_le (min_le_right ..)⟩
  intro z hz
  obtain ⟨q,hq⟩ := mem_iUnion.mp (cover hz)
  obtain ⟨hq,hzq⟩ := mem_iUnion.mp hq
  have hqT : q ∈ T := fd.mem_toFinset.mpr hq
  have hqsmall := (hit q (Finset.mem_union_left _ hqT)).trans_le (min_le_left ..)
  have ne : t.carrier.Nonempty := ⟨a,interior_subset (t.core (mem_singleton a))⟩
  obtain ⟨x,hx,distx⟩ := (infDist_lt_iff ne).mp hqsmall
  exact (infDist_le_dist_of_mem hx).trans_lt ((dist_triangle z q x).trans_lt (by linarith [mem_ball.mp hzq]))

theorem reserve_next_gap {a : E} (s : Stage {a} univ) (F Q : Finset E) (bd : (Q : Set E) ⊆ range e)
    {κ : ℝ} (visit : ∀ (T : Finset E), (T : Set E) ⊆ euclideanTile → ∀ ρ > 0,
      ∃ (t : Stage {a} univ) (_m : Move s t F κ), ∀ q ∈ T, infDist q t.carrier < ρ)
    {r : ℝ} (hr : 0 < r) :
    ∀ ζ > 0, ∃ (t : Stage {a} univ) (_m : Move s t F κ),
      Gap t r ∧ ∀ q ∈ Q, infDist q t.carrier < ζ := by
  have go (T : Finset E) (ok : (T : Set E) ⊆ euclideanTile) (ρ : ℝ) (hρ : 0 < ρ) := visit T ok ρ hρ
  intro ζ hζ
  obtain ⟨t,m,_,gap,hits⟩ := reserve_next_gap_with s F Q bd (fun _ => True) (κ := κ)
    (fun T ok ρ hρ => by obtain ⟨t,m,hit⟩ := go T ok ρ hρ; exact ⟨t,m,trivial,hit⟩) hr ζ hζ
  exact ⟨t,m,gap,hits⟩

/-- An explicit advance scale works simultaneously for all actual incoming
charts whose inverses stay in this neighborhood of a reference inverse on
the tile. Only an inverse displacement, never a derivative, is compared. -/
theorem reference_inverse_scale {a : E} (reference : Stage {a} univ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ κ > 0, κ ≤ α/4 ∧ ∀ (s t : Stage {a} univ) {F : Finset E} (_m : Move s t F κ),
      (∀ y ∈ euclideanTile, dist (s.chart.symm y) (reference.chart.symm y) < β/32) →
      ∀ y, dist (t.chart.symm y) (s.chart.symm y) < β/4 := by
  obtain ⟨b,hb,mod⟩ := Metric.uniformContinuousOn_iff.mp
    (euclideanTile_isCompact.uniformContinuousOn_of_continuous reference.chart.symm.continuous.continuousOn)
    (β/16) (by positivity)
  refine ⟨min (α/4) b,lt_min (by positivity) hb,min_le_left ..,?_⟩
  intro s t F m close
  apply m.inverse_small (by positivity)
  intro x hx y hy hxy
  have mid := mod x hx y hy (hxy.trans_le (min_le_right ..))
  have dx := close x hx
  have dy := close y hy
  have h₁ := dist_triangle (s.chart.symm x) (reference.chart.symm x) (reference.chart.symm y)
  have h₂ := dist_triangle (s.chart.symm x) (reference.chart.symm y) (s.chart.symm y)
  rw [dist_comm (reference.chart.symm y) (s.chart.symm y)] at h₂
  linarith

end RauzyN4.BingProtectedForwardScale

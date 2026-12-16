import RauzyN4.BingHereditarySchedule
import RauzyN4.BingInverseTailDebt

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingForwardTileLimit
open BingOriginalSphereRetraction BingActualPairedStage BingProtectedForwardScale
open BingPairedRenewal BingHereditarySchedule BingInverseTailDebt
open BingGreedyChartChain (chart_solid)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000

/-- Only the forward bill is used. The function is the uniform limit of the
very charts that realize the repairs. Its exact closed-ball image is the
original tile, and its unit-sphere image covers the entire original boundary. -/
theorem continuous_tile_image {a : E} {seed : Stage {a} univ} {Q Z α r ε η}
    (C : Chain seed Q Z α r ε η) (sa : Summable α) (rr : Tendsto r atTop (𝓝 0)) :
    ∃ F : E → E, Continuous F ∧ TendstoUniformly (fun n => (C.stage n).chart) F atTop ∧
      (∀ n x, dist ((C.stage n).chart x) (F x) ≤ ∑' k, α (n+k)) ∧
      F '' closedBall (0:E) 1 = euclideanTile ∧ range e ⊆ F '' sphere (0:E) 1 ∧
      closure (⋃ n, (C.stage n).carrier) = euclideanTile := by
  have step (x : E) (n : ℕ) : dist ((C.stage n).chart x) ((C.stage (n+1)).chart x) ≤ α n :=
    (dist_comm ..).trans_le ((C.step n).forward x).le
  choose F pt using fun x => cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable α (step x) sa)
  have bill (n : ℕ) (x : E) : dist ((C.stage n).chart x) (F x) ≤ ∑' k, α (n+k) :=
    dist_le_tsum_of_dist_le_of_tendsto α (step x) sa (pt x) n
  have tail : Tendsto (fun n => ∑' k, α (n+k)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using (tendsto_sum_nat_add α)
  have hu : TendstoUniformly (fun n => (C.stage n).chart) F atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro t ht
    filter_upwards [tail.eventually (gt_mem_nhds ht)] with n hn x
    exact (dist_comm ..).trans_lt ((bill n x).trans_lt hn)
  have cont : Continuous F := hu.continuous (Frequently.of_forall fun n => (C.stage n).chart.continuous)
  have sub (n : ℕ) : (C.stage n).carrier ⊆ euclideanTile :=
    fun _ h => interior_subset (euclideanInside_eq_interior ▸ (C.stage n).inside h)
  have solid : F '' closedBall (0:E) 1 ⊆ euclideanTile := by
    rintro _ ⟨x,hx,rfl⟩
    exact euclideanTile_isClosed.mem_of_tendsto (pt x) (Eventually.of_forall (fun n =>
      sub n ((chart_solid _).subset (mem_image_of_mem _ hx))))
  have fill (U : Set E) (q : E)
      (near : ∀ t > 0, ∀ N : ℕ, ∃ (n : ℕ) (_ : N ≤ n) (p : E), p ∈ U ∧ dist ((C.stage n).chart p) q < t)
      (hc : IsCompact U) : q ∈ F '' U := by
    apply (hc.image cont).isClosed.closure_eq.subset
    apply Metric.mem_closure_iff.mpr
    intro t ht
    obtain ⟨N,small⟩ := eventually_atTop.mp (tail.eventually (gt_mem_nhds (half_pos ht)))
    obtain ⟨n,hn,z,hz,close⟩ := near (t/2) (half_pos ht) N
    refine ⟨F z,mem_image_of_mem _ hz,(dist_triangle q ((C.stage n).chart z) _).trans_lt ?_⟩
    linarith [bill n z,small n hn,dist_comm q ((C.stage n).chart z)]
  have late (q : E) (hq : q ∈ euclideanTile) (t : ℝ) (ht : 0 < t) (N : ℕ) :
      ∃ n ≥ N, infDist q (C.stage n).carrier < t := by
    obtain ⟨M,hM⟩ := eventually_atTop.mp (rr.eventually (gt_mem_nhds ht))
    let j := max M N
    exact ⟨j+1,(le_max_right ..).trans (Nat.le_succ j),(C.globalGap j q hq).trans (hM j (le_max_left ..))⟩
  have body : F '' closedBall (0:E) 1 = euclideanTile := by
    refine Subset.antisymm solid ?_
    intro q hq
    apply fill _ q _ (isCompact_closedBall _ _)
    intro t ht N
    obtain ⟨n,hn,near⟩ := late q hq t ht N
    have ne : (C.stage n).carrier.Nonempty := ⟨a,interior_subset ((C.stage n).core (mem_singleton a))⟩
    obtain ⟨x,hx,hqx⟩ := (infDist_lt_iff ne).mp near
    obtain ⟨z,hz,rfl⟩ := (chart_solid _).symm.subset hx
    exact ⟨n,hn,z,hz,(dist_comm ..).trans_lt hqx⟩
  have boundary : range e ⊆ F '' sphere (0:E) 1 := by
    intro q hq
    apply fill _ q _ (isCompact_sphere _ _)
    intro t ht N
    have hqT := euclideanTile_isClosed.frontier_subset (boundaryEmbedding_range_eq_frontier.subset hq)
    obtain ⟨n,hn,near⟩ := late q hqT t ht N
    obtain ⟨p,he⟩ := frontier_foot (C.stage n) hq
    exact ⟨n,hn,p.val,p.property,he.trans_lt near⟩
  refine ⟨F,cont,hu,bill,body,boundary,Subset.antisymm (closure_minimal (iUnion_subset sub) euclideanTile_isClosed) ?_⟩
  rw [← body]
  rintro _ ⟨z,hz,rfl⟩
  exact isClosed_closure.mem_of_tendsto (pt z) (Eventually.of_forall (fun n =>
    subset_closure (mem_iUnion.mpr ⟨n,(chart_solid _).subset (mem_image_of_mem _ hz)⟩)))

/-- Every point of a prescribed original boundary sequence is visited with
both errors tending to zero on all sufficiently late stages, using the very
same label for the two errors at each visit. -/
theorem dense_paired_tail {a : E} (seed : Stage {a} univ) (d : ℕ → E)
    (bd : ∀ j, d j ∈ range e) (K : Set E) (op : IsOpen K) (covers : euclideanTile ⊆ K)
    (B : Set E) (clB : IsClosed B) (oldB : B ⊆ range e) (miss : ∀ j, d j ∉ B)
    (α r : ℕ → ℝ) (hα : ∀ n, 0 < α n) (hr : ∀ n, 0 < r n)
    (sa : Summable α) (rr : Tendsto r atTop (𝓝 0)) :
    let Q := fun n => (Finset.range (n+1)).image d
    let accuracy := fun n (_ : ↥(Q n)) => r n
    ∃ (C : Chain seed Q (fun n => (Kᶜ ∪ B) ∪ (thickening (r n) (range e))ᶜ) α r accuracy accuracy) (F : E → E),
      Continuous F ∧ TendstoUniformly (fun n => (C.stage n).chart) F atTop ∧
      (∀ n x, dist ((C.stage n).chart x) (F x) ≤ ∑' k, α (n+k)) ∧
      F '' closedBall (0:E) 1 = euclideanTile ∧ range e ⊆ F '' sphere (0:E) 1 ∧
      closure (⋃ n, (C.stage n).carrier) = euclideanTile ∧
      (∀ j n, j ≤ n → ∃ p : S2,
        dist (d j) ((C.stage (n+1)).chart p.val) < r n ∧
        dist ((C.stage (n+1)).chart.symm (d j)) p.val < r n) ∧
      (∀ j, LateInverseSphere C.stage (d j)) ∧
      (∀ n, EqOn (C.stage n).chart.symm seed.chart.symm Kᶜ) ∧
      ∀ n, EqOn (C.stage n).chart.symm seed.chart.symm B := by
  classical
  intro Q accuracy
  have qB (n : ℕ) : (Q n : Set E) ⊆ range e := by
    intro q h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact bd j
  have bT : range e ⊆ euclideanTile := boundaryEmbedding_range_eq_frontier.subset.trans euclideanTile_isClosed.frontier_subset
  have sep (n : ℕ) : Disjoint (Q n : Set E) ((Kᶜ ∪ B) ∪ (thickening (r n) (range e))ᶜ) := by
    apply disjoint_left.mpr
    intro z hz hbad
    obtain (outside | old) | far := hbad
    · exact outside (covers (bT (qB n hz)))
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      exact miss j old
    · exact far (mem_thickening_iff.mpr ⟨z,qB n hz,by simpa using hr n⟩)
  obtain ⟨C⟩ := build seed Q qB (fun n => (Kᶜ ∪ B) ∪ (thickening (r n) (range e))ᶜ) (fun _ => (op.isClosed_compl.union clB).union isOpen_thickening.isClosed_compl) sep α r hα hr
    accuracy accuracy (fun n _ => hr n) (fun n _ => hr n)
  obtain ⟨F,cont,hF,bill,body,sphere,joinD⟩ := continuous_tile_image C sa rr
  have paired (j n : ℕ) (hj : j ≤ n) : ∃ p : S2, dist (d j) ((C.stage (n+1)).chart p.val) < r n ∧
      dist ((C.stage (n+1)).chart.symm (d j)) p.val < r n := by
    let i : ↥(Q n) := ⟨d j,Finset.mem_image_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
    exact ⟨(C.step n).label i,(C.step n).meets i⟩
  have outside : ∀ {s u : Stage {a} univ} {A : Finset E} {κ : ℝ} (m : BingProtectedPhysicalMoves.Move s u A κ),
      EqOn u.chart.symm s.chart.symm Kᶜ := by
    intro s u A κ m y hy
    have fix : m.physical y = y := m.exterior (fun hv => hy (covers (interior_subset (euclideanInside_eq_interior ▸ hv))))
    rw [m.chart]
    change s.chart.symm (m.physical.symm y) = _
    rw [m.physical.symm_apply_eq.mpr fix.symm]
  refine ⟨C,F,cont,hF,bill,body,sphere,joinD,paired,?_,?_,?_⟩
  · intro j N t ht
    obtain ⟨M,hm⟩ := eventually_atTop.mp (rr.eventually (gt_mem_nhds ht))
    let n := max j (max N M)
    obtain ⟨p,_,near⟩ := paired j n (le_max_left ..)
    refine ⟨n+1,((le_max_left N M).trans (le_max_right ..)).trans (Nat.le_succ n),?_⟩
    exact (infDist_le_dist_of_mem p.property).trans_lt (near.trans (hm n ((le_max_right ..).trans (le_max_right ..))))
  · intro n
    induction n with
    | zero => exact outside C.initial
    | succ n ih =>
      exact fun y hy => ((C.step n).corrected.protectedInverse (Or.inl (Or.inl hy))).trans
        ((outside (C.step n).move hy).trans (ih hy))

  · intro n
    induction n with
    | zero => exact C.initial.inverse_boundary.mono oldB
    | succ n ih =>
      intro y hy
      exact ((C.step n).corrected.protectedInverse (Or.inl (Or.inr hy))).trans
        (((C.step n).move.inverse_boundary (oldB hy)).trans (ih hy))

end RauzyN4.BingForwardTileLimit

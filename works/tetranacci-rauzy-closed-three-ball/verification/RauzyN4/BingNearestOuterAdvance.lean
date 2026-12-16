import RauzyN4.BingPaidOuterSamples

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingNearestOuterAdvance
open BingOriginalSphereRetraction BingActualPairedStage BingPrescribedOpenHit BingDisjointAttachedBatch
open BingPairedFrontierRooms R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1700000

private theorem along {x q : E} (hne : x ≠ q) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ ball x r, dist y q + min r (dist x q)/4 < dist x q := by
  let d := dist x q
  let m := min r d
  have hd : 0 < d := dist_pos.mpr hne
  have hm : 0 < m := lt_min hr hd
  have md : m ≤ d := min_le_right ..
  have mr : m ≤ r := min_le_left ..
  let k := (m/2)/d
  have hk : 0 < k := div_pos (half_pos hm) hd
  have hk1 : k < 1 := (div_lt_one hd).mpr (by linarith)
  have kd : k*d = m/2 := div_mul_cancel₀ _ hd.ne'
  let y := x+k • (q-x)
  have yx : dist y x = m/2 := by
    rw [dist_eq_norm,show y-x = k • (q-x) by dsimp [y]; abel,norm_smul,
      Real.norm_of_nonneg hk.le,← dist_eq_norm,dist_comm q x]
    exact kd
  have yq : dist y q = (1-k)*d := by
    rw [dist_eq_norm,show y-q = (1-k) • (x-q) by dsimp [y]; module,
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hk1.le),← dist_eq_norm]
  exact ⟨y,mem_ball.mpr (yx.trans_lt (by linarith)),by change dist y q + m/4 < d; rw [yq]; nlinarith⟩

/-- The direction from a true nearest frontier point to the prescribed
outer target has a definite gain in each available work radius. -/
theorem nearest_frontier {D : Set E} (hc : IsCompact D) (hne : D.Nonempty)
    {q : E} (hout : q ∉ D) : ∃ x ∈ frontier D, dist x q = infDist q D ∧
      ∀ r > 0, ∃ y ∈ ball x r, dist y q + min r (infDist q D)/4 < infDist q D := by
  obtain ⟨x,hx,hd⟩ := hc.exists_infDist_eq_dist hne q
  have h : dist x q = infDist q D := (dist_comm x q).trans hd.symm
  have hn : x ≠ q := fun he => hout (he ▸ hx)
  have ray (r : ℝ) (hr : 0 < r) := along hn hr
  refine ⟨x,⟨subset_closure hx,?_⟩,h,fun r hr => h ▸ ray r hr⟩
  intro hi
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hi)
  obtain ⟨y,hy,less⟩ := ray r hr
  have lower : infDist q D ≤ dist q y := infDist_le_dist_of_mem (interior_subset (sub hy))
  have hm : 0 < min r (dist x q) := lt_min hr (dist_pos.mpr hn)
  rw [dist_comm q y,← h] at lower
  linarith

structure Batch {a : E} (𝓑 : Set (Set E)) (Ω : Set E) (s t : Stage {a} univ)
    (Q : Finset E) (α β : ℝ) where
  foot : ↥(Q : Set E) → E
  radius : ↥(Q : Set E) → ℝ
  radius_pos : ∀ i, 0 < radius i
  nearest : ∀ i, foot i ∈ frontier s.carrier ∧ dist (foot i) i.val = infDist i.val s.carrier
  task : ↥(Q : Set E) → Set E
  before : ∀ i, task i ∈ 𝓑 ∧ (task i).Nonempty ∧
    closure (task i) ⊆ ball (foot i) (radius i) \ s.carrier
  diameter : ∀ i, diam (ball (foot i) (radius i)) < α/2 ∧
    diam (s.chart.symm '' ball (foot i) (radius i)) < β/2
  paired : ∀ i, s.chart.symm (foot i) ∈ sphere (0:E) 1 ∧
    ∀ y ∈ ball (foot i) (radius i), dist y (foot i) < α/8 ∧
      dist (s.chart.symm y) (s.chart.symm (foot i)) < β/8
  paid : ActualPaidBlock Ω (⋃ i, ball (foot i) (radius i)) s t α β
  nested : s.carrier ⊆ t.carrier
  hit : ∀ i, (task i ∩ interior t.carrier).Nonempty
  gain : ∀ i, infDist i.val t.carrier + min (radius i) (infDist i.val s.carrier)/4 < infDist i.val s.carrier

/-- The finite exterior centers are given before the room, the newly unhit
basis tasks and both modifications. No choice of starting chart is required.
In particular this applies again to the very output it constructs. -/
theorem nearest_successor {a : E} (s : Stage {a} univ) (Q : Finset E)
    (out : ∀ q ∈ Q, q ∉ s.carrier) {𝓑 : Set (Set E)} (hb : IsTopologicalBasis 𝓑)
    {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ t : Stage {a} univ, Nonempty (Batch 𝓑 Ω s t Q α β) := by
  classical
  let I := ↥(Q : Set E)
  have sel (i : I) := nearest_frontier s.pl.isPolyhedron.isCompact
    (show s.carrier.Nonempty from ⟨a,interior_subset (s.core (mem_singleton a))⟩) (out i.val i.property)
  choose x xf xd ray using sel
  let C := (Finset.univ : Finset I).image x
  have hc : (C : Set E) ⊆ frontier s.carrier := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact xf i
  obtain ⟨R⟩ := prepare s C hc hα hβ
  let j (i : I) : ↥(C : Set E) := ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  let r (i : I) := R.rad (j i)
  let d (i : I) := infDist i.val s.carrier
  let m (i : I) := min (r i) (d i)/4
  have hpos (i : I) : 0 < d i := by
    change 0 < infDist i.val s.carrier
    rw [← xd i]
    exact dist_pos.mpr (fun he => out i.val i.property (he ▸ s.pl.isPolyhedron.isClosed.frontier_subset (xf i)))
  have hm (i : I) : 0 < m i := div_pos (lt_min (R.positive _) (hpos i)) (by norm_num)
  have select_basis (i : I) : ∃ O ∈ 𝓑, O.Nonempty ∧ closure O ⊆ R.work (j i) ∩ ball i.val (d i - m i) := by
    obtain ⟨y,hy,hgain⟩ := ray i (r i) (R.positive _)
    have hy' : y ∈ R.work (j i) ∩ ball i.val (d i-m i) := ⟨hy,mem_ball.mpr (by
      change dist y i.val + m i < d i at hgain; linarith)⟩
    obtain ⟨r₀,h₀,hsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.inter isOpen_ball).mem_nhds hy')
    obtain ⟨O,hO,hym,sub⟩ := hb.exists_subset_of_mem_open (mem_ball_self (x := y) (half_pos h₀)) isOpen_ball
    exact ⟨O,hO,⟨y,hym⟩,(closure_minimal (sub.trans ball_subset_closedBall) isClosed_closedBall).trans
      ((closedBall_subset_ball (half_lt_self h₀)).trans hsub)⟩
  choose O hO hn sub using select_basis
  have pre (i : I) : (O i ∩ R.work (j i)).Nonempty := by
    obtain ⟨y,hy⟩ := hn i
    exact ⟨y,hy,(sub i (subset_closure hy)).1⟩
  obtain ⟨t,b,_,inc,served⟩ := R.serve_on s Subset.rfl (fun _ => rfl) hα hβ hΩ heΩ Finset.univ j O (fun i _ => pre i)
  have eqW : (⋃ i ∈ (Finset.univ : Finset I), R.work (j i)) = ⋃ i, ball (x i) (r i) := by simp [Rooms.work,j,r]
  have pay : ActualPaidBlock Ω (⋃ i, ball (x i) (r i)) s t α β := {b with physicalFix := eqW ▸ b.physicalFix}
  refine ⟨t,⟨⟨x,r,(fun i => R.positive (j i)),(fun i => ⟨xf i,xd i⟩),O,?_,(fun i => R.diameters (j i) hα hβ),
    ?_,pay,inc,(fun i => served i (Finset.mem_univ _)),?_⟩⟩⟩
  · intro i
    refine ⟨hO i,hn i,?_⟩
    intro y hy
    obtain ⟨hw,hl⟩ := sub i hy
    refine ⟨hw,fun hyd => ?_⟩
    have hlow : d i ≤ dist i.val y := infDist_le_dist_of_mem hyd
    have hu : dist y i.val < d i-m i := hl
    rw [dist_comm i.val y] at hlow
    linarith [hm i]
  · intro i
    obtain ⟨p,hp,he⟩ := s.boundary.symm.subset (xf i)
    have hs : s.chart.symm (x i) = p := s.chart.symm_apply_eq.mpr he.symm
    exact ⟨hs.symm ▸ hp,fun y hy => ⟨(mem_ball.mp hy).trans (R.size (j i)),R.source (j i) y (ball_subset_closedBall hy)⟩⟩
  · intro i
    obtain ⟨y,hy,hyI⟩ := served i (Finset.mem_univ _)
    have hu : dist y i.val < d i-m i := (sub i (subset_closure hy)).2
    have hd : infDist i.val t.carrier ≤ dist i.val y := infDist_le_dist_of_mem (interior_subset hyI)
    rw [dist_comm i.val y] at hd
    change infDist i.val t.carrier + m i < d i
    linarith

end RauzyN4.BingNearestOuterAdvance

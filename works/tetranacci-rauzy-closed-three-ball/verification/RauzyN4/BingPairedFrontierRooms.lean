import RauzyN4.BingPaidAccessFamily

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPairedFrontierRooms
open BingOriginalSphereRetraction BingActualPairedStage BingPairedOpenPocket
open BingPrescribedOpenHit BingDisjointAttachedBatch BingPaidAccessFamily R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- These are open physical balls centered on the actual frontier, with closed
supports inside the original open side. A single source coordinate works on
the entire ball, including every path used by the modifications. -/
structure Rooms {a : E} (s : Stage {a} univ) (C : Finset E) (α β : ℝ) where
  rad : ↥(C : Set E) → ℝ
  positive : ∀ i, 0 < rad i
  safe : ∀ i, closedBall i.val (rad i) ⊆ euclideanInside \ {a}
  source : ∀ i, ∀ y ∈ closedBall i.val (rad i), dist (s.chart.symm y) (s.chart.symm i.val) < β/8
  size : ∀ i, rad i < α/8
  separate : ∀ i j, i ≠ j → Disjoint (closedBall i.val (rad i)) (closedBall j.val (rad j))
  bottom : (C : Set E) ⊆ frontier s.carrier

def Rooms.work {a : E} {s : Stage {a} univ} {C : Finset E} {α β : ℝ}
    (R : Rooms s C α β) (i : ↥(C : Set E)) : Set E := ball i.val (R.rad i)

theorem prepare {a : E} (s : Stage {a} univ) (C : Finset E) (hc : (C : Set E) ⊆ frontier s.carrier)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : Nonempty (Rooms s C α β) := by
  classical
  let I := ↥(C : Set E)
  let U (i j : I) : Set E := if i = j then univ else {w | dist w i.val < dist w j.val}
  have ho (i j : I) : IsOpen (U i j) := by
    by_cases h : i = j
    · simp [U,h]
    · simpa [U,h] using isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const :
          Continuous (fun w : E => dist w j.val))
  have hxi (i j : I) : i.val ∈ U i j := by
    by_cases h : i = j
    · simp [U,h]
    · simp [U,h,show i.val ≠ j.val from fun he => h (Subtype.ext he)]
  let cell (i : I) := ⋂ j, U i j
  have hsafe (i : I) : i.val ∈ euclideanInside \ {a} := by
    have hf := hc i.property
    refine ⟨s.inside (s.pl.isPolyhedron.isClosed.frontier_subset hf),?_⟩
    intro h
    exact hf.2 ((mem_singleton_iff.mp h).symm ▸ s.core (mem_singleton a))
  have exists_r (i : I) : ∃ r > 0, r < α/8 ∧ closedBall i.val r ⊆ cell i ∩ (euclideanInside \ {a}) ∧
      ∀ y ∈ closedBall i.val r, dist (s.chart.symm y) (s.chart.symm i.val) < β/8 := by
    have n₀ : cell i ∈ 𝓝 i.val := (isOpen_iInter_of_finite (ho i)).mem_nhds (mem_iInter.mpr (hxi i))
    have n₁ := (euclideanInside_isOpen.sdiff isClosed_singleton).mem_nhds (hsafe i)
    have n₂ := s.chart.symm.continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (s.chart.symm i.val) (show 0 < β/8 by positivity))
    obtain ⟨r₀,h₀,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem n₀ n₁) n₂)
    let r := min (r₀/2) (α/16)
    have hr : 0 < r := lt_min (half_pos h₀) (by positivity)
    have hrr : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self h₀)
    have hs := (closedBall_subset_ball hrr).trans hsub
    exact ⟨r,hr,(min_le_right ..).trans_lt (by linarith),hs.trans inter_subset_left,fun _ hy => (hs hy).2⟩
  choose r hr small subs src using exists_r
  refine ⟨⟨r,hr,(fun i => (subs i).trans inter_subset_right),src,small,?_,hc⟩⟩
  intro i j hne
  apply disjoint_left.mpr
  intro y hy hz
  have h₁ := mem_iInter.mp ((subs i hy).1) j
  have h₂ := mem_iInter.mp ((subs j hz).1) i
  have d₁ : dist y i.val < dist y j.val := by simpa [U,hne] using h₁
  have d₂ : dist y j.val < dist y i.val := by simpa [U,Ne.symm hne] using h₂
  exact (lt_asymm d₁ d₂)

theorem Rooms.diameters {a : E} {s : Stage {a} univ} {C : Finset E} {α β : ℝ}
    (R : Rooms s C α β) (i : ↥(C : Set E)) (hα : 0 < α) (hβ : 0 < β) :
    diam (R.work i) < α/2 ∧ diam (s.chart.symm '' R.work i) < β/2 := by
  have hs : s.chart.symm '' R.work i ⊆ closedBall (s.chart.symm i.val) (β/8) := by
    rintro _ ⟨y,hy,rfl⟩
    exact mem_closedBall.mpr (R.source i y (ball_subset_closedBall hy)).le
  exact ⟨(diam_le_of_subset_closedBall (R.positive i).le ball_subset_closedBall).trans_lt (by linarith [R.size i]),
    (diam_le_of_subset_closedBall (by positivity) hs).trans_lt (by linarith)⟩

/-- A finite batch may list the same room many times. Tasks only have to
meet their assigned actual room and are selected before either modification. -/
theorem Rooms.serve_on {ι : Type} [DecidableEq ι] {a : E} {s : Stage {a} univ} {C : Finset E}
    {α β : ℝ} (R : Rooms s C α β) (v : Stage {a} univ) (inc₀ : s.carrier ⊆ v.carrier)
    (coords : ∀ i, v.chart.symm '' R.work i = s.chart.symm '' R.work i) (hα : 0 < α) (hβ : 0 < β) {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) (I : Finset ι) (j : ι → ↥(C : Set E)) (O : ι → Set E)
    (hit : ∀ i ∈ I, (O i ∩ R.work (j i)).Nonempty) :
    ∃ (t : Stage {a} univ) (b : ActualPaidBlock Ω (⋃ i ∈ I, R.work (j i)) v t α β),
      Confined I (fun i => R.work (j i)) b.physical ∧ v.carrier ⊆ t.carrier ∧
      ∀ i ∈ I, (O i ∩ interior t.carrier).Nonempty := by
  classical
  have choose_point (i : ι) : ∃ y : E, i ∈ I → y ∈ O i ∩ R.work (j i) := by
    by_cases h : i ∈ I
    · obtain ⟨y,hy⟩ := hit i h
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun hi => (h hi).elim⟩
  choose point hpoint using choose_point
  have safe (i : ι) (_hi : i ∈ I) : R.work (j i) ⊆ (euclideanInside ∩ univ) \ {a} := by
    intro y hy
    have h := R.safe (j i) (ball_subset_closedBall hy)
    exact ⟨⟨h.1,mem_univ _⟩,h.2⟩
  have touch (i : ι) (_hi : i ∈ I) : (R.work (j i) ∩ v.carrier).Nonempty :=
    ⟨(j i).val,mem_ball_self (R.positive _),inc₀ (s.pl.isPolyhedron.isClosed.frontier_subset (R.bottom (j i).property))⟩
  have sep (i : ι) (_hi : i ∈ I) (k : ι) (_hk : k ∈ I) :
      R.work (j i) = R.work (j k) ∨ Disjoint (R.work (j i)) (R.work (j k)) := by
    by_cases h : j i = j k
    · exact Or.inl (congrArg R.work h)
    · exact Or.inr ((R.separate _ _ h).mono ball_subset_closedBall ball_subset_closedBall)
  have hf (i : ι) (_hi : i ∈ I) (x : E) (hx : x ∈ R.work (j i)) (y : E) (hy : y ∈ R.work (j i)) :
      dist x y < α/2 := by
    exact (dist_triangle_right x y (j i).val).trans_lt (by linarith [mem_ball.mp hx,mem_ball.mp hy,R.size (j i)])
  have hin (i : ι) (_hi : i ∈ I) (x : E) (hx : x ∈ R.work (j i)) (y : E) (hy : y ∈ R.work (j i)) :
      dist (v.chart.symm x) (v.chart.symm y) < β/2 := by
    have close (z : E) (hz : z ∈ R.work (j i)) : dist (v.chart.symm z) (s.chart.symm (j i).val) < β/8 := by
      obtain ⟨w,hw,eq⟩ := (coords (j i)).subset (mem_image_of_mem v.chart.symm hz)
      rw [← eq]
      exact R.source (j i) w (ball_subset_closedBall hw)
    exact (dist_triangle_right _ _ (s.chart.symm (j i).val)).trans_lt (by linarith [close x hx,close y hy])
  obtain ⟨t,b,conf,inc,hh⟩ := paid_batch v hΩ heΩ I (fun i => R.work (j i)) point
    (fun _ _ => isOpen_ball) (fun _ _ => (convex_ball _ _).isPreconnected) safe touch
    (fun i hi => (hpoint i hi).2) sep hα hβ hf hin
  exact ⟨t,b,conf,inc,fun i hi => ⟨point i,(hpoint i hi).1,hh i hi⟩⟩

end RauzyN4.BingPairedFrontierRooms

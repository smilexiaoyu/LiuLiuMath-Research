import RauzyN4.ContinuumRefinement

/-! A genuine path in a closed continuum obtained as a uniform polygon limit. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Continuum
set_option maxHeartbeats 4000000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Complete
variable [CompleteSpace E]

theorem Polygon.exists_path_in_set {S : Set E} (hS : SmallConnected S) (hclosed : IsClosed S)
    {R : ℝ} (hR : 0<R) {x y : E} (p : Polygon S R x y) :
    ∃ γ : Path x y,∀ t,γ t ∈ S := by
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete (p.approximations_cauchy hS hR)
  have hscale : Tendsto (scale R) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/2 : ℝ)|<1)
    change Tendsto (fun n : ℕ => R*(1/2 : ℝ)^n) atTop (𝓝 (0 : ℝ))
    simpa using h.const_mul R
  have hmem (t : unitInterval) : f t ∈ S := by
    rw [← hclosed.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.mp (hf.eval_const t)) (ε/2) (half_pos hε)
    have h2 := hscale.eventually (Iio_mem_nhds (half_pos hε))
    obtain ⟨n,hn1,hn2⟩ := (h1.and h2).exists
    obtain ⟨z,hz,hzn⟩ := (p.sequence hS hR n).point_near_set t
    refine ⟨z,hz,?_⟩
    have ht : dist (f t) (p.approximations hS hR n t)<ε/2 := by rwa [dist_comm]
    change dist (p.approximations hS hR n t) z≤ scale R n at hzn
    calc
      dist (f t) z ≤ dist (f t) (p.approximations hS hR n t)+dist (p.approximations hS hR n t) z :=
        dist_triangle _ _ _
      _ < ε := by linarith
  have hsource : f 0=x := by
    have h0 : Tendsto (fun n => p.approximations hS hR n 0) atTop (𝓝 x) := by
      change Tendsto (fun n => (p.sequence hS hR n).path 0) atTop (𝓝 x)
      simpa only [Path.source] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
    exact tendsto_nhds_unique (hf.eval_const 0) h0
  have htarget : f 1=y := by
    have h1 : Tendsto (fun n => p.approximations hS hR n 1) atTop (𝓝 y) := by
      change Tendsto (fun n => (p.sequence hS hR n).path 1) atTop (𝓝 y)
      simpa only [Path.target] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y))
    exact tendsto_nhds_unique (hf.eval_const 1) h1
  exact ⟨⟨f,hsource,htarget⟩,hmem⟩

end Complete

theorem smallConnected_of_compact_locallyConnected {S : Set E}
    (hcompact : IsCompact S) [LocallyConnectedSpace S] : SmallConnected S := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hcompact
  intro ε hε
  have hlocal (x : S) : ∃ V : Set S,V ∈ 𝓝 x ∧ IsPreconnected V ∧ V ⊆ Metric.ball x (ε/2) := by
    exact (locallyConnectedSpace_iff_connected_subsets.mp inferInstance) x (Metric.ball x (ε/2))
      (Metric.ball_mem_nhds x (half_pos hε))
  choose V hV hconn hsub using hlocal
  have hcover : (univ : Set S) ⊆ ⋃ x : S,interior (V x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hV x)⟩
  obtain ⟨δ,hδ,hballs⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x : S => isOpen_interior (s := V x)) hcover
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy hxy
  let a : S := ⟨x,hx⟩
  let b : S := ⟨y,hy⟩
  obtain ⟨z,hz⟩ := hballs a (mem_univ a)
  have ha : a ∈ V z := interior_subset (hz (by simpa using hδ))
  have hb : b ∈ V z := interior_subset (hz (by
    change dist y x<δ
    simpa only [dist_comm] using hxy))
  refine ⟨Subtype.val '' V z,?_,(hconn z).image _ continuous_subtype_val.continuousOn,
    ⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,?_⟩
  · rintro t ⟨t',ht',rfl⟩
    exact t'.property
  · rintro u ⟨u',hu',rfl⟩ v ⟨v',hv',rfl⟩
    have hu : dist u' z<ε/2 := hsub z hu'
    have hv : dist v' z<ε/2 := hsub z hv'
    change dist u' v'≤ε
    have ht := dist_triangle u' z v'
    rw [dist_comm z v'] at ht
    linarith

theorem isPathConnected_of_compact_locallyConnected [CompleteSpace E] {S : Set E}
    (hcompact : IsCompact S) (hconnected : IsConnected S) [LocallyConnectedSpace S] :
    IsPathConnected S := by
  have hsmall := smallConnected_of_compact_locallyConnected hcompact
  obtain ⟨x,hx⟩ := hconnected.nonempty
  refine ⟨x,hx,?_⟩
  intro y hy
  let R := Metric.diam S+1
  have hR : 0<R := by dsimp [R]; linarith [Metric.diam_nonneg (s := S)]
  have hdiam : ∀ a ∈ S,∀ b ∈ S,dist a b≤R := by
    intro a ha b hb
    exact (Metric.dist_le_diam_of_mem hcompact.isBounded ha hb).trans (by dsimp [R]; linarith)
  let p : Polygon S R x y := .edge S Subset.rfl hconnected.isPreconnected hx hy hdiam
  exact p.exists_path_in_set hsmall hcompact.isClosed hR

end RauzyN4.Continuum

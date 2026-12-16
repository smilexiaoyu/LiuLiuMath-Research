import RauzyN4.BingUniformStageGain
import RauzyN4.BingAnchorChartFloor

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingGreedyChartChain
open BingOriginalSphereRetraction BingActualPairedStage BingUniformStageGain R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The same increment is paid for in both labelled error functions. -/
def Gain {C W : Set E} (s t : Stage C W) (r : ℝ) : Prop :=
  (∀ p : S2, dist (t.chart p.val) (e p) + r ≤ dist (s.chart p.val) (e p)) ∧
  (∀ p : S2, dist (t.chart.symm (e p)) p.val + r ≤ dist (s.chart.symm (e p)) p.val)

private theorem half_best {C W Ω : Set E} (s : Stage C W) (hC : IsCompact C) (hW : IsOpen W)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (t : Stage C W) (r : ℝ), Advance Ω s t α β ∧ 0 < r ∧ Gain s t r ∧
      ∀ (u : Stage C W) (k : ℝ), Advance Ω s u α β → Gain s u k → k / 2 ≤ r := by
  classical
  let A : Set ℝ := {k | ∃ u : Stage C W, Advance Ω s u α β ∧ Gain s u k}
  obtain ⟨u,hu⟩ := exists_advance s hC hW hΩ heΩ hα hβ
  obtain ⟨b,hb,hf⟩ := hu.2.2.2.1
  obtain ⟨c,hc,hi⟩ := hu.2.2.2.2
  have hmem : min b c ∈ A := ⟨u,hu,fun p => (add_le_add_right (min_le_left _ _) _).trans (hf p),
    fun p => (add_le_add_right (min_le_right _ _) _).trans (hi p)⟩
  let : SimplyConnectedSpace S2 := sphereTwoSimplyConnectedSpace
  let p : S2 := Classical.choice (inferInstance : Nonempty S2)
  have hbd : BddAbove A := by
    refine ⟨dist (s.chart p.val) (e p), ?_⟩
    rintro k ⟨t,_,hg⟩
    linarith [hg.1 p,(dist_nonneg : 0 ≤ dist (t.chart p.val) (e p))]
  have hpos : 0 < sSup A := (lt_min hb hc).trans_le (le_csSup hbd hmem)
  obtain ⟨r,⟨t,ht,hr⟩,hnear⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨_,hmem⟩) (half_lt_self hpos)
  refine ⟨t,r,ht,(half_pos hpos).trans hnear,hr,?_⟩
  intro v k hv hk
  have h := le_csSup hbd (show k ∈ A from ⟨v,hv,hk⟩)
  linarith

/-- Construct an actual infinite chain with fixed spending ceilings. Its selected
gains are summable and dominate half of every competing gain at the same stage.
No summability of the ceilings or chart displacements is asserted. -/
theorem exists_chain {C W Ω : Set E} (s : Stage C W) (hC : IsCompact C) (hW : IsOpen W)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (seq : ℕ → Stage C W) (r : ℕ → ℝ), seq 0 = s ∧ (∀ n, 0 < r n) ∧ Summable r ∧
      (∀ n, Advance Ω (seq n) (seq (n+1)) α β ∧ Gain (seq n) (seq (n+1)) (r n)) ∧
      ∀ n (t : Stage C W) k, Advance Ω (seq n) t α β → Gain (seq n) t k → k/2 ≤ r n := by
  classical
  choose next val adv hp gain comp using fun z : Stage C W => half_best z hC hW hΩ heΩ hα hβ
  let seq : ℕ → Stage C W := Nat.rec s (fun _ z => next z)
  let r (n : ℕ) := val (seq n)
  let : SimplyConnectedSpace S2 := sphereTwoSimplyConnectedSpace
  let p : S2 := Classical.choice (inferInstance : Nonempty S2)
  let err (n : ℕ) := dist ((seq n).chart p.val) (e p)
  have sum (n : ℕ) : (∑ j ∈ Finset.range n, r j) + err n ≤ err 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h : err (n+1) + r n ≤ err n := (gain (seq n)).1 p
      linarith
  have sr : Summable r := summable_of_sum_range_le (c := err 0) (fun n => (hp _).le) (fun n => by
    have he : 0 ≤ err n := dist_nonneg
    linarith [sum n])
  exact ⟨seq,r,rfl,fun n => hp (seq n),sr,fun n => ⟨adv (seq n),gain (seq n)⟩,fun n => comp (seq n)⟩

/-- A uniformly convergent subsequence with uniformly convergent inverses cannot
have its whole limiting surface in the open working side away from the core. -/
theorem no_separated_subsequence {C W Ω : Set E} (hC : IsCompact C) (hW : IsOpen W)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (s : ℕ → Stage C W) (r : ℕ → ℝ) (hr : Summable r)
    (hbest : ∀ n (t : Stage C W) k, Advance Ω (s n) t α β → Gain (s n) t k → k/2 ≤ r n)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (G : E ≃ₜ E)
    (hf : TendstoUniformly (fun n => (s (k n)).chart) G atTop)
    (hi : TendstoUniformly (fun n => (s (k n)).chart.symm) G.symm atTop) :
    ¬ G '' sphere (0:E) 1 ⊆ (euclideanInside ∩ W) \ C := by
  intro hP
  obtain ⟨_,_,b,c,hb,hc,hevt⟩ := eventually_same_pair hC hW hΩ heΩ _ G hf hi hP hα hβ
  have hl : Tendsto (fun n => r (k n)) atTop (𝓝 0) := hr.tendsto_atTop_zero.comp hk
  have low : ∀ᶠ n in atTop, r (k n) < min b c / 2 :=
    hl.eventually_lt_const (half_pos (lt_min hb hc))
  obtain ⟨n,⟨t,_,_,ht,hf',hi'⟩,hlt⟩ := (hevt.and low).exists
  apply (not_le_of_gt hlt)
  exact hbest (k n) t _ ht ⟨fun p => (add_le_add_right (min_le_left ..) _).trans (hf' p),
    fun p => (add_le_add_right (min_le_right ..) _).trans (hi' p)⟩

/-- The frontier record already determines the original closed ball in the actual chart. -/
theorem chart_solid {C W : Set E} (s : Stage C W) : s.chart '' closedBall (0:E) 1 = s.carrier := by
  have hpre : s.chart.symm '' s.carrier = closedBall (0:E) 1 := by
    apply DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed
      (s.pl.isPolyhedron.isCompact.image s.chart.symm.continuous)
      (s.chart.symm.image_interior s.carrier ▸ s.pl.interior_nonempty.image s.chart.symm)
      (convex_closedBall (0:E) 1) isClosed_closedBall
    rw [← s.chart.symm.image_frontier, ← s.boundary, s.chart.image_symm, s.chart.preimage_image,
      frontier_closedBall (0:E) one_ne_zero]
  rw [← hpre,s.chart.image_symm,s.chart.image_preimage]

/-- The label of the protected physical anchor stays in the open source ball
and is exactly the same at every actual successor. -/
theorem anchor_coordinate {a : E} {W Ω : Set E} (s : ℕ → Stage {a} W) {α β : ℕ → ℝ}
    (step : ∀ n, Advance Ω (s n) (s (n+1)) (α n) (β n)) :
    ∃ z ∈ ball (0:E) 1, ∀ n, (s n).chart z = a := by
  have h := (s 0).core (mem_singleton a)
  rw [← chart_solid (s 0), ← (s 0).chart.image_interior, interior_closedBall _ one_ne_zero] at h
  obtain ⟨z,hz,ha⟩ := h
  refine ⟨z,hz,?_⟩
  intro n
  induction n with
  | zero => exact ha
  | succ n ih =>
    obtain ⟨H,_,_,_,hfix,_,_,_,ht⟩ := (step n).1
    rw [ht (ball_subset_closedBall hz)]
    exact (congrArg H ih).trans (hfix (fun h => h.2 (mem_singleton a)))

/-- For the original n4, away from the source anchor the only possible obstruction
in the full precision open set is an actual contact with the original boundary. -/
theorem subsequential_boundary_contact {a : E} {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (s : ℕ → Stage {a} univ) (r : ℕ → ℝ) (hr : Summable r)
    (step : ∀ n, Advance Ω (s n) (s (n+1)) α β)
    (hbest : ∀ n (t : Stage {a} univ) d, Advance Ω (s n) t α β → Gain (s n) t d → d/2 ≤ r n)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (G : E ≃ₜ E)
    (hf : TendstoUniformly (fun n => (s (k n)).chart) G atTop)
    (hi : TendstoUniformly (fun n => (s (k n)).chart.symm) G.symm atTop) :
    ∃ p q : S2, G p.val = e q := by
  obtain ⟨z,hz,ha⟩ := anchor_coordinate s step
  have hGa : G z = a := tendsto_nhds_unique (hf.tendsto_at z)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ha (k n)).symm))
  have hn := no_separated_subsequence isCompact_singleton isOpen_univ hΩ heΩ hα hβ s r hr hbest k hk G hf hi
  by_contra! hmiss
  apply hn
  rintro _ ⟨x,hx,rfl⟩
  let p : S2 := ⟨x,hx⟩
  have ht : G x ∈ euclideanTile := euclideanTile_isCompact.isClosed.mem_of_tendsto (hf.tendsto_at x)
    (Eventually.of_forall fun n => by
      have f := (s (k n)).boundary.subset (mem_image_of_mem (s (k n)).chart hx)
      have u := (s (k n)).inside ((s (k n)).pl.isPolyhedron.isClosed.frontier_subset f)
      exact interior_subset (euclideanInside_eq_interior ▸ u))
  have hi' : G x ∈ euclideanInside := by
    rw [euclideanInside_eq_interior]
    by_contra notin
    have hfro : G x ∈ frontier euclideanTile := ⟨subset_closure ht,notin⟩
    obtain ⟨q,hq⟩ := boundaryEmbedding_range_eq_frontier.symm.subset hfro
    exact hmiss p q hq.symm
  refine ⟨⟨hi',mem_univ _⟩,?_⟩
  intro he
  have hxz : x = z := G.injective (he.trans hGa.symm)
  exact (mem_ball.mp (hxz.symm ▸ hz)).ne (mem_sphere.mp hx)

end RauzyN4.BingGreedyChartChain

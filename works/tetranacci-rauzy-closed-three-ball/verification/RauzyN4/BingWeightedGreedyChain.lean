import RauzyN4.BingWeightedStageCore
import RauzyN4.BingWeightedBoundaryEnergy
import RauzyN4.BingLocalizedWeightedAdvance

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingWeightedGreedyChain
open BingOriginalSphereRetraction BingActualPairedStage R148ActualEuclideanBoundarySphere
open BingWeightedStageCore BingWeightedBoundaryEnergy BingStableChartCorrection
open BingOriginalDenseMarks (sphereParameter denseRange_sphereParameter)
open R148ActualSphereCompactification TetranacciFixedWord

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- Gain is an actual decrease of the positive weighted sum of the labelled
forward errors. It does not demand a common decrease at every parameter. -/
def Gain {C W : Set E} (s t : Stage C W) (r : ℝ) : Prop :=
  energy t.chart + r ≤ energy s.chart

private theorem half_best {C W Ω : Set E} (s : Stage C W)
    (hC : IsCompact C) (hW : IsOpen W) (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (t : Stage C W) (r : ℝ), WeakAdvance Ω s t α β ∧ 0 < r ∧ Gain s t r ∧
      ∀ (u : Stage C W) (k : ℝ), WeakAdvance Ω s u α β → Gain s u k → k / 2 ≤ r := by
  classical
  let A : Set ℝ := {k | ∃ u : Stage C W, WeakAdvance Ω s u α β ∧ Gain s u k}
  obtain ⟨u,hu⟩ := exists_advance s hC hW hΩ heΩ hα hβ
  have huw := of_advance hu
  obtain ⟨b,hb,hf⟩ := hu.2.2.2.1
  have hg : Gain s u (BingWeightedBoundaryEnergy.weight 0 * b) :=
    energy_gain_of_mark s.chart u.chart 0 b huw.2.2.2.1 (hf (sphereParameter 0))
  have hmem : BingWeightedBoundaryEnergy.weight 0 * b ∈ A := ⟨u,huw,hg⟩
  have hbd : BddAbove A := by
    refine ⟨energy s.chart, ?_⟩
    rintro k ⟨t,_,ht⟩
    have h : energy t.chart + k ≤ energy s.chart := ht
    linarith [energy_nonneg t.chart]
  have hpos : 0 < sSup A :=
    (mul_pos (weight_pos 0) hb).trans_le (le_csSup hbd hmem)
  obtain ⟨r,⟨t,ht,hr⟩,hnear⟩ :=
    exists_lt_of_lt_csSup (show A.Nonempty from ⟨_,hmem⟩) (half_lt_self hpos)
  refine ⟨t,r,ht,(half_pos hpos).trans hnear,hr,?_⟩
  intro v k hv hk
  have h := le_csSup hbd (show k ∈ A from ⟨v,hv,hk⟩)
  linarith

/-- An actual weighted greedy chain. Every transition includes a real inverse
coordinate correction with strictly positive inverse-labelled improvement.
The gains are summable, while the fixed displacement ceilings need not be. -/
theorem exists_chain {C W Ω : Set E} (seed : Stage C W)
    (hC : IsCompact C) (hW : IsOpen W) (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (s : ℕ → Stage C W) (r : ℕ → ℝ), s 0 = seed ∧
      (∀ n, 0 < r n) ∧ Summable r ∧
      (∀ n, WeakAdvance Ω (s n) (s (n+1)) α β ∧ Gain (s n) (s (n+1)) (r n)) ∧
      ∀ n (t : Stage C W) d, WeakAdvance Ω (s n) t α β → Gain (s n) t d → d/2 ≤ r n := by
  classical
  choose next val adv hp gain best using
    fun z : Stage C W => half_best z hC hW hΩ heΩ hα hβ
  let s : ℕ → Stage C W := Nat.rec seed (fun _ z => next z)
  let r (n : ℕ) := val (s n)
  have sum (n : ℕ) : (∑ j ∈ Finset.range n, r j) + energy (s n).chart ≤ energy (s 0).chart := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h : energy (s (n+1)).chart + r n ≤ energy (s n).chart := gain (s n)
      linarith
  have sr : Summable r := summable_of_sum_range_le
    (c := energy (s 0).chart) (fun n => (hp _).le) (fun n => by
      linarith [sum n,energy_nonneg (s n).chart])
  exact ⟨s,r,rfl,fun n => hp (s n),sr,
    fun n => ⟨adv (s n),gain (s n)⟩,fun n => best (s n)⟩

/-- A local forward correction at one original dense parameter is followed by
the actual inverse-coordinate correction. Thus the resulting competitor has
the full paired geometry, both budgets, and a uniform positive weighted gain.
No competitor stage, path, correction or gain is supplied as an input. -/
theorem local_weighted_progress {a : E} {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) (G : E ≃ₜ E) (i : ℕ)
    (hp : G (sphereParameter i).val ∈ euclideanInside \ {a})
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ δ d : ℝ, 0 < δ ∧ 0 < d ∧
      ∀ s : Stage {a} univ, BiClose δ s.chart G →
        ∃ t : Stage {a} univ, WeakAdvance Ω s t α β ∧ Gain s t d := by
  obtain ⟨H,δ,b,hδ,hb,hH,hfix,hnear⟩ :=
    BingLocalizedWeightedAdvance.localized_nonincrease G (sphereParameter i) hp
      (half_pos hα) (half_pos hβ)
  refine ⟨δ,BingWeightedBoundaryEnergy.weight i * b,hδ,mul_pos (weight_pos i) hb,?_⟩
  intro s hs
  obtain ⟨hf,hi,hnon,hmark⟩ := hnear s.chart hs
  have hfix' : EqOn H id ((euclideanInside ∩ univ) \ {a})ᶜ := by
    simpa only [inter_univ] using hfix
  let L := s.chart.trans H
  have hLU : L '' sphere (0:E) 1 ⊆ euclideanInside := by
    rintro _ ⟨x,hx,rfl⟩
    apply BingStableChartCorrection.stays H
      (hfix.mono (compl_subset_compl.mpr (fun _ hz => hz.1)))
    exact s.inside (s.pl.isPolyhedron.isClosed.frontier_subset
      (s.boundary.subset (mem_image_of_mem s.chart hx)))
  have hpre : L.symm '' range e ⊆ L ⁻¹' Ω := by
    rintro _ ⟨x,hx,rfl⟩
    change L (L.symm x) ∈ Ω
    simpa using heΩ hx
  obtain ⟨J,c,hc,hJ,hJfix,hclosed,hf',hi',hgain'⟩ :=
    BingCompactPLAdvance.inverse_compact_step L hLU
      (hΩ.preimage L.continuous) hpre (half_pos hα) (half_pos hβ)
  have hJball : EqOn J id (closedBall (0:E) 1) := fun _ hx => hJfix (fun h => h.2 hx)
  let t := transferredStage s H J hH hfix' hJball
  have hforward (p : S2) :
      dist (t.chart p.val) (e p) ≤ dist (s.chart p.val) (e p) := by
    change dist ((J.symm.trans L) p.val) (e p) ≤ _
    rw [hclosed (sphere_subset_closedBall p.property)]
    exact hnon p
  refine ⟨t,?_,?_⟩
  · refine ⟨⟨H,J,hH,hJ,hfix',hJfix,rfl,rfl,hclosed⟩,?_,?_,hforward,⟨c,hc,?_⟩⟩
    · intro x
      have h₁ : dist (t.chart x) (L x) < α/2 := hf' x
      have h₂ : dist (L x) (s.chart x) < α/2 := hf x
      exact (dist_triangle (t.chart x) (L x) (s.chart x)).trans_lt (by linarith)
    · intro y
      have h₁ : dist (t.chart.symm y) (L.symm y) < β/2 := hi' y
      have h₂ : dist (L.symm y) (s.chart.symm y) < β/2 := hi y
      exact (dist_triangle (t.chart.symm y) (L.symm y) (s.chart.symm y)).trans_lt (by linarith)
    · intro p
      have he : H (e p) = e p := hfix (fun h =>
        actualComplementPair.left_subset_compl h.1
          (boundaryEmbedding_range.subset (mem_range_self p)))
      have hinv : H.symm (e p) = e p := H.symm_apply_eq.mpr he.symm
      have hL : L.symm (e p) = s.chart.symm (e p) := congrArg s.chart.symm hinv
      exact hL ▸ hgain' p
  · apply energy_gain_of_mark s.chart t.chart i b hforward
    change dist ((J.symm.trans L) (sphereParameter i).val) (e (sphereParameter i)) + b ≤ _
    rw [hclosed (sphere_subset_closedBall (sphereParameter i).property)]
    exact hmark

/-- A weighted greedy chain cannot have a doubly uniform subsequential limit
with even one original dense parameter in the open side away from the anchor.
Unlike a common minimum gain, the weighted gain detects each such parameter. -/
theorem no_interior_mark {a : E} {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (s : ℕ → Stage {a} univ) (r : ℕ → ℝ) (hr : Summable r)
    (hbest : ∀ n (t : Stage {a} univ) d,
      WeakAdvance Ω (s n) t α β → Gain (s n) t d → d/2 ≤ r n)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (G : E ≃ₜ E)
    (hf : TendstoUniformly (fun n => (s (k n)).chart) G atTop)
    (hi : TendstoUniformly (fun n => (s (k n)).chart.symm) G.symm atTop) :
    ∀ i, G (sphereParameter i).val ∉ euclideanInside \ {a} := by
  intro i hp
  obtain ⟨δ,d,hδ,hd,hstep⟩ := local_weighted_progress hΩ heΩ G i hp hα hβ
  have close : ∀ᶠ n in atTop, BiClose δ (s (k n)).chart G := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hf δ hδ,
      Metric.tendstoUniformly_iff.mp hi δ hδ] with n hfn hin
    exact ⟨fun x => (dist_comm _ _).trans_lt (hfn x),
      fun y => (dist_comm _ _).trans_lt (hin y)⟩
  have small : ∀ᶠ n in atTop, r (k n) < d/2 :=
    (hr.tendsto_atTop_zero.comp hk).eventually_lt_const (half_pos hd)
  obtain ⟨n,hn,hsmall⟩ := (close.and small).exists
  obtain ⟨t,ht,hg⟩ := hstep (s (k n)) hn
  exact (not_le_of_gt hsmall) (hbest (k n) t d ht hg)

/-- The same weighted chain excludes every interior point of the limiting
source sphere, using only density and its fixed interior anchor. -/
theorem limit_boundary_avoids_inside {a : E} {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (s : ℕ → Stage {a} univ) (r : ℕ → ℝ) (hr : Summable r)
    (step : ∀ n, WeakAdvance Ω (s n) (s (n+1)) α β)
    (hbest : ∀ n (t : Stage {a} univ) d,
      WeakAdvance Ω (s n) t α β → Gain (s n) t d → d/2 ≤ r n)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (G : E ≃ₜ E)
    (hf : TendstoUniformly (fun n => (s (k n)).chart) G atTop)
    (hi : TendstoUniformly (fun n => (s (k n)).chart.symm) G.symm atTop) :
    ∀ p : S2, G p.val ∉ euclideanInside := by
  obtain ⟨z,hz,hza⟩ := BingWeightedStageCore.anchor_coordinate s step
  have hGa : G z = a := tendsto_nhds_unique (hf.tendsto_at z)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hza (k n)).symm))
  have hmarks := no_interior_mark hΩ heΩ hα hβ s r hr hbest k hk G hf hi
  intro p hp
  have hpa : G p.val ≠ a := by
    intro he
    have hx : p.val = z := G.injective (he.trans hGa.symm)
    exact (mem_ball.mp (hx.symm ▸ hz)).ne (mem_sphere.mp p.property)
  let V : Set S2 := (fun q : S2 => G q.val) ⁻¹' (euclideanInside \ {a})
  have hV : IsOpen V := (euclideanInside_isOpen.sdiff isClosed_singleton).preimage
    (G.continuous.comp continuous_subtype_val)
  obtain ⟨i,hi⟩ := denseRange_sphereParameter.exists_mem_open hV ⟨p,hp,hpa⟩
  exact hmarks i hi

/-- For a homeomorphic limit of actual inner balls, exclusion of all interior
points gives the entire original frontier, not merely a contact. Connectedness
of the original inside and the protected interior anchor supply the reverse
inclusion. There is no assumed pointwise boundary labelling or image coverage. -/
theorem whole_boundary_of_no_interior {a : E} (ha : a ∈ euclideanInside)
    (s : ℕ → Stage {a} univ) (k : ℕ → ℕ) (G : E ≃ₜ E)
    (hf : TendstoUniformly (fun n => (s (k n)).chart) G atTop)
    (anchor : ∃ z ∈ ball (0:E) 1, G z = a)
    (avoid : ∀ p : S2, G p.val ∉ euclideanInside) :
    G '' sphere (0:E) 1 = range e := by
  let B : Set E := G '' closedBall (0:E) 1
  have hBc : IsClosed B := ((isCompact_closedBall (0:E) 1).image G.continuous).isClosed
  have hBT : B ⊆ euclideanTile := by
    rintro _ ⟨x,hx,rfl⟩
    apply euclideanTile_isCompact.isClosed.mem_of_tendsto (hf.tendsto_at x)
    apply Eventually.of_forall
    intro n
    have hxB : (s (k n)).chart x ∈ (s (k n)).carrier :=
      (BingGreedyChartChain.chart_solid (s (k n))).subset (mem_image_of_mem _ hx)
    exact interior_subset (euclideanInside_eq_interior ▸ (s (k n)).inside hxB)
  have hfront : G '' sphere (0:E) 1 = frontier B := by
    dsimp only [B]
    rw [← G.image_frontier, frontier_closedBall (0:E) one_ne_zero]
  have hPS : frontier B ⊆ range e := by
    rw [← hfront]
    rintro _ ⟨x,hx,rfl⟩
    apply boundaryEmbedding_range_eq_frontier.symm.subset
    refine ⟨subset_closure (hBT (mem_image_of_mem G (sphere_subset_closedBall hx))),?_⟩
    simpa only [← euclideanInside_eq_interior] using avoid ⟨x,hx⟩
  obtain ⟨z,hz,hza⟩ := anchor
  have haB : a ∈ interior B := by
    dsimp only [B]
    rw [← G.image_interior, interior_closedBall (0:E) one_ne_zero]
    exact ⟨z,hz,hza⟩
  have hUB : euclideanInside ⊆ interior B := by
    apply euclideanInside_isConnected.isPreconnected.subset_left_of_subset_union
      isOpen_interior hBc.isOpen_compl
      (disjoint_left.mpr fun _ hx ho => ho (interior_subset hx)) _ ⟨a,ha,haB⟩
    intro x hx
    by_cases hi : x ∈ interior B
    · exact Or.inl hi
    · exact Or.inr (fun hb => actualComplementPair.left_subset_compl hx
        (boundaryEmbedding_range.subset (hPS ⟨subset_closure hb,hi⟩)))
  have hTB : euclideanTile ⊆ B := by
    rw [← closureInside]
    exact closure_minimal (hUB.trans interior_subset) hBc
  have hEq : B = euclideanTile := Subset.antisymm hBT hTB
  exact hfront.trans ((congrArg frontier hEq).trans boundaryEmbedding_range_eq_frontier.symm)

/-- Every doubly uniformly convergent cofinal subsequence of this weighted
greedy chain has exactly the original whole sphere as its boundary image. -/
theorem subsequential_whole_boundary {a : E} {Ω : Set E} (ha : a ∈ euclideanInside)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (s : ℕ → Stage {a} univ) (r : ℕ → ℝ) (hr : Summable r)
    (step : ∀ n, WeakAdvance Ω (s n) (s (n+1)) α β)
    (hbest : ∀ n (t : Stage {a} univ) d,
      WeakAdvance Ω (s n) t α β → Gain (s n) t d → d/2 ≤ r n)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (G : E ≃ₜ E)
    (hf : TendstoUniformly (fun n => (s (k n)).chart) G atTop)
    (hi : TendstoUniformly (fun n => (s (k n)).chart.symm) G.symm atTop) :
    G '' sphere (0:E) 1 = range e := by
  obtain ⟨z,hz,hza⟩ := BingWeightedStageCore.anchor_coordinate s step
  have hGa : G z = a := tendsto_nhds_unique (hf.tendsto_at z)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hza (k n)).symm))
  exact whole_boundary_of_no_interior ha s k G hf ⟨z,hz,hGa⟩
    (limit_boundary_avoids_inside hΩ heΩ hα hβ s r hr step hbest k hk G hf hi)

private theorem four_images (H : E ≃ₜ E) (himage : H '' sphere (0:E) 1 = range e) :
    let Φ := planeEuclideanHomeomorph.trans H.symm
    Φ '' closure (range projectedPrefix) = closedBall (0:E) 1 ∧
    Φ '' frontier (closure (range projectedPrefix)) = sphere (0:E) 1 ∧
    Φ '' interior (closure (range projectedPrefix)) = ball (0:E) 1 ∧
    Φ '' (closure (range projectedPrefix))ᶜ = (closedBall (0:E) 1)ᶜ := by
  have hrev : H.symm '' range e = sphere (0:E) 1 := by
    rw [← himage,H.image_symm,H.preimage_image]
  let Φ := planeEuclideanHomeomorph.trans H.symm
  have fr : Φ '' frontier (planeTranslate 0) = sphere (0:E) 1 := by
    change (H.symm ∘ planeEuclideanHomeomorph) '' frontier (planeTranslate 0) = _
    rw [Set.image_comp]
    rw [boundaryEmbedding_range] at hrev
    exact hrev
  rw [closure_projectedPrefixes_eq_planeTile]
  exact ⟨OriginalBallSide.same_map_original_body Φ fr,fr,
    OriginalBallSide.same_map_original_interior Φ fr,OriginalBallSide.same_map_original_exterior Φ fr⟩

/-- Construct one actual paired weighted chain on a common working ball. If
that very chain has the two stage-independent compact-domain moduli, a common
subsequence gives an ambient homeomorphism of the complete original boundary
and all four literal projected-prefix sets. No cofinal parameter matching,
boundary image approximation, or limiting image inclusion is an extra input. -/
theorem original_chain {a o : E} (ha : a ∈ euclideanInside) {R α β : ℝ}
    (hwork : euclideanTile ⊆ ball o R) (hα : 0 < α) (hβ : 0 < β) :
    ∃ (s : ℕ → Stage {a} univ) (r : ℕ → ℝ), Summable r ∧ (∀ n, 0 < r n) ∧
      (∀ n, WeakAdvance (ball o R) (s n) (s (n+1)) α β ∧ Gain (s n) (s (n+1)) (r n)) ∧
      (∀ n (t : Stage {a} univ) d,
        WeakAdvance (ball o R) (s n) t α β → Gain (s n) t d → d/2 ≤ r n) ∧
      (UniformEquicontinuous (fun (n : ℕ) (x : (s 0).chart ⁻¹' closedBall o R) => (s n).chart x) →
       UniformEquicontinuous (fun (n : ℕ) (x : closedBall o R) => (s n).chart.symm x) →
       ∃ (σ : ℕ → ℕ) (H : E ≃ₜ E) (u : ℕ → ℝ), StrictMono σ ∧ Summable u ∧
         (∀ n x, dist ((s (σ n)).chart x) ((s (σ (n+1))).chart x) ≤ u n) ∧
         (∀ n y, dist ((s (σ n)).chart.symm y) ((s (σ (n+1))).chart.symm y) ≤ u n) ∧
         TendstoUniformly (fun n => (s (σ n)).chart) H atTop ∧
         TendstoUniformly (fun n => (s (σ n)).chart.symm) H.symm atTop ∧
         H '' sphere (0:E) 1 = range e ∧
         let Φ := planeEuclideanHomeomorph.trans H.symm
         Φ '' closure (range projectedPrefix) = closedBall (0:E) 1 ∧
         Φ '' frontier (closure (range projectedPrefix)) = sphere (0:E) 1 ∧
         Φ '' interior (closure (range projectedPrefix)) = ball (0:E) 1 ∧
         Φ '' (closure (range projectedPrefix))ᶜ = (closedBall (0:E) 1)ᶜ) := by
  have hwin : range e ⊆ ball o R := boundaryEmbedding_range_eq_frontier ▸
    (euclideanTile_isCompact.isClosed.frontier_subset.trans hwork)
  obtain ⟨seed⟩ := initial_stage isCompact_singleton (singleton_subset_iff.mpr ha)
    isOpen_univ (subset_univ _)
  obtain ⟨s,r,_,hp,hsum,hs,hbest⟩ :=
    exists_chain seed isCompact_singleton isOpen_univ isOpen_ball hwin hα hβ
  refine ⟨s,r,hsum,hp,hs,hbest,?_⟩
  intro mf mi
  let K := closedBall o R
  let S := (s 0).chart ⁻¹' K
  have out := BingWeightedStageCore.fixed_outside (a := a)
    ((euclideanInside_eq_interior ▸ interior_subset).trans (hwork.trans ball_subset_closedBall))
    ball_subset_closedBall s (fun n => (hs n).1)
  have book := fun n =>
    BingReconstructionCompactness.working_pair_of_exterior (s 0).chart (s n).chart K (out n)
  obtain ⟨σ,hσ,f,g,hf,hi⟩ := BingReconstructionCompactness.same_subsequence_of_two_moduli
    (fun n => (s n).chart) (s 0).chart
    ((s 0).chart.isCompact_preimage.mpr (isCompact_closedBall o R)) (isCompact_closedBall o R)
    (fun n => (book n).1) (fun n => (book n).2.1) out (fun n => (book n).2.2) mf mi
  obtain ⟨τ,hτ,df,di⟩ := BingReconstructionCompactness.geometric_subsequence
    (fun n => (s (σ n)).chart) hf hi
  let ρ := σ ∘ τ
  have hm : StrictMono ρ := hσ.comp hτ
  let u (n : ℕ) := 2 * BingCofinalDenseCrossings.accuracy 1 n
  have hu : Summable u := (BingCofinalDenseCrossings.summable_accuracy 1).mul_left 2
  obtain ⟨H,hF,hI,_⟩ := BingAmbientLimit.exists_homeomorph_of_summable_control
    (fun n => (s (ρ n)).chart) u hu df di
  have himage := subsequential_whole_boundary ha isOpen_ball hwin hα hβ s r hsum
    (fun n => (hs n).1) hbest ρ hm.tendsto_atTop H hF hI
  exact ⟨ρ,H,u,hm,hu,df,di,hF,hI,himage,four_images H himage⟩

end RauzyN4.BingWeightedGreedyChain

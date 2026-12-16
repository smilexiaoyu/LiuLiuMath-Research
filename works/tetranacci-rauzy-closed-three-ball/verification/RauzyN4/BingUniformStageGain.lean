import RauzyN4.BingStableChartCorrection

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingUniformStageGain
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- One physical correction and one inverse-coordinate correction work, with
fixed positive gains, on every actual chart sufficiently close in both directions.
The reference surface can be nonpolyhedral. The working set is the given open set. -/
theorem uniform_pair {C W Ω : Set E} (hC : IsCompact C) (hW : IsOpen W) (hΩ : IsOpen Ω)
    (heΩ : range e ⊆ Ω) (G : E ≃ₜ E)
    (hP : G '' sphere (0:E) 1 ⊆ (euclideanInside ∩ W) \ C)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (H J : E ≃ₜ E) (δ b c : ℝ), 0 < δ ∧ 0 < b ∧ 0 < c ∧
      IsPLHomeomorphOn H univ univ ∧ IsPLHomeomorphOn J univ univ ∧
      ∀ s : Stage C W, BiClose δ s.chart G →
        ∃ t : Stage C W, t.carrier = H '' s.carrier ∧ t.chart = J.symm.trans (s.chart.trans H) ∧
          Advance Ω s t α β ∧
          (∀ p : S2, dist (t.chart p.val) (e p) + b ≤ dist (s.chart p.val) (e p)) ∧
          (∀ p : S2, dist (t.chart.symm (e p)) p.val + c ≤ dist (s.chart.symm (e p)) p.val) := by
  obtain ⟨K,hK,heK,hKΩ⟩ := exists_compact_between (isCompact_range e.continuous) hΩ heΩ
  obtain ⟨r,hr,hbuf⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  obtain ⟨H,J,b,c,hb,hc,hH,hJ,hfix,hj,hhf,hhi,hb',hc'⟩ :=
    reference_pair hC hW isOpen_interior heK G hP (half_pos hα) (half_pos hβ)
  let F := J.symm.trans (G.trans H)
  have uH : UniformContinuous H := uniform_of_fixed_off_compact euclideanTile_isCompact H
    (hfix.mono (compl_subset_compl.mpr (fun _ hx => interior_subset (euclideanInside_eq_interior ▸ hx.1.1))))
  have uJ : UniformContinuous J := by
    apply uniform_of_fixed_off_compact (hK.image (G.trans H).symm.continuous)
    apply hj.mono
    apply compl_subset_compl.mpr
    intro x hx
    exact ⟨(G.trans H) x,interior_subset hx.1,(G.trans H).symm_apply_apply x⟩
  let m := min (min (min α β) (min b c)) r
  have hm : 0 < m := lt_min (lt_min (lt_min hα hβ) (lt_min hb hc)) hr
  have hmα : m ≤ α := (min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..))
  have hmβ : m ≤ β := (min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..))
  have hmb : m ≤ b := (min_le_left ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hmc : m ≤ c := (min_le_left ..).trans ((min_le_right ..).trans (min_le_right ..))
  have hmr : m ≤ r := min_le_right .. 
  obtain ⟨u,hu,hHu⟩ := Metric.uniformContinuous_iff.mp uH (m/8) (by positivity)
  obtain ⟨v,hv,hJv⟩ := Metric.uniformContinuous_iff.mp uJ (m/8) (by positivity)
  let δ := min (m/8) (min u v)
  have hδ : 0 < δ := lt_min (by positivity) (lt_min hu hv)
  have hδm : δ ≤ m/8 := min_le_left .. 
  have hδu : δ ≤ u := (min_le_right ..).trans (min_le_left ..)
  have hδv : δ ≤ v := (min_le_right ..).trans (min_le_right ..)
  refine ⟨H,J,δ,b/2,c/2,hδ,half_pos hb,half_pos hc,hH,hJ,?_⟩
  intro s hs
  have hjball : EqOn J id (closedBall (0:E) 1) := fun _ hx => hj (fun hh => hh.2 hx)
  let t := transferredStage s H J hH hfix hjball
  have htrans (x : E) : t.chart x = H (s.chart (J.symm x)) := rfl
  have hF (x : E) : dist (t.chart x) (F x) < m/8 := hHu ((hs.1 _).trans_le hδu)
  have hI (y : E) : dist (t.chart.symm y) (F.symm y) < m/8 := hJv ((hs.2 _).trans_le hδv)
  have g0 (x : E) : dist (G x) (s.chart x) < m/8 := (dist_comm _ _).trans_lt ((hs.1 x).trans_le hδm)
  have i0 (x : E) : dist (G.symm x) (s.chart.symm x) < m/8 := (dist_comm _ _).trans_lt ((hs.2 x).trans_le hδm)
  have forward (x : E) : dist (t.chart x) (s.chart x) < α := by
    have h0 : dist (F x) (G x) < α/2 := hhf x
    have h1 := dist_triangle (t.chart x) (F x) (s.chart x)
    have h2 := dist_triangle (F x) (G x) (s.chart x)
    linarith [hF x,g0 x]
  have inverse (y : E) : dist (t.chart.symm y) (s.chart.symm y) < β := by
    have h0 : dist (F.symm y) (G.symm y) < β/2 := hhi y
    have h1 := dist_triangle (t.chart.symm y) (F.symm y) (s.chart.symm y)
    have h2 := dist_triangle (F.symm y) (G.symm y) (s.chart.symm y)
    linarith [hI y,i0 y]
  have fg (p : S2) : dist (t.chart p.val) (e p) + b/2 ≤ dist (s.chart p.val) (e p) := by
    have h0 : dist (F p.val) (e p) + b ≤ dist (G p.val) (e p) := hb' p
    have h1 := dist_triangle (t.chart p.val) (F p.val) (e p)
    have h2 := dist_triangle (G p.val) (s.chart p.val) (e p)
    linarith [hF p.val,g0 p.val]
  have ig (p : S2) : dist (t.chart.symm (e p)) p.val + c/2 ≤ dist (s.chart.symm (e p)) p.val := by
    have h0 : dist (F.symm (e p)) p.val + c ≤ dist (G.symm (e p)) p.val := hc' p
    have h1 := dist_triangle (t.chart.symm (e p)) (F.symm (e p)) p.val
    have h2 := dist_triangle (G.symm (e p)) (s.chart.symm (e p)) p.val
    linarith [hI (e p),i0 (e p)]
  refine ⟨t,rfl,rfl,⟨⟨H,J,hH,hJ,hfix,?_,rfl,rfl,?_⟩, forward, inverse,
    ⟨b/2,half_pos hb,fg⟩,⟨c/2,half_pos hc,ig⟩⟩,fg,ig⟩
  · apply hj.mono
    apply compl_subset_compl.mpr
    intro x hx
    refine ⟨hbuf (mem_thickening_iff.mpr ⟨(G.trans H) x,interior_subset hx.1,?_⟩),hx.2⟩
    have h : dist (H (s.chart x)) (H (G x)) < m/8 := hHu ((hs.1 x).trans_le hδu)
    change dist (H (s.chart x)) (H (G x)) < r
    linarith
  · intro x hx
    rw [htrans,show J.symm x = x from J.symm_apply_eq.mpr (hjball hx).symm]
    rfl

/-- On a doubly uniformly convergent actual chain whose limit frontier is strictly
in the working side, the same pair works at every sufficiently late index. -/
theorem eventually_same_pair {C W Ω : Set E} (hC : IsCompact C) (hW : IsOpen W) (hΩ : IsOpen Ω)
    (heΩ : range e ⊆ Ω) (s : ℕ → Stage C W) (G : E ≃ₜ E)
    (hf : TendstoUniformly (fun n => (s n).chart) G atTop)
    (hi : TendstoUniformly (fun n => (s n).chart.symm) G.symm atTop)
    (hP : G '' sphere (0:E) 1 ⊆ (euclideanInside ∩ W) \ C)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (H J : E ≃ₜ E) (b c : ℝ), 0 < b ∧ 0 < c ∧
      ∀ᶠ n in atTop, ∃ t : Stage C W, t.carrier = H '' (s n).carrier ∧
        t.chart = J.symm.trans ((s n).chart.trans H) ∧ Advance Ω (s n) t α β ∧
        (∀ p : S2, dist (t.chart p.val) (e p) + b ≤ dist ((s n).chart p.val) (e p)) ∧
        (∀ p : S2, dist (t.chart.symm (e p)) p.val + c ≤ dist ((s n).chart.symm (e p)) p.val) := by
  obtain ⟨H,J,δ,b,c,hδ,hb,hc,_,_,h⟩ := uniform_pair hC hW hΩ heΩ G hP hα hβ
  refine ⟨H,J,b,c,hb,hc,?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hf δ hδ,Metric.tendstoUniformly_iff.mp hi δ hδ]
    with n hfn hin
  exact h (s n) ⟨fun x => (dist_comm _ _).trans_lt (hfn x),fun y => (dist_comm _ _).trans_lt (hin y)⟩

end RauzyN4.BingUniformStageGain

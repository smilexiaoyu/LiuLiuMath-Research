import RauzyN4.BingFinitePocketHits

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingOriginalFiniteTaskBatch
open BingOriginalSphereRetraction BingActualPairedStage BingCoupledCaptureBudget
open BingGreedyChartChain (chart_solid)
open BingPrescribedOpenHit BingFinitePocketHits BingFiniteExteriorReposition
open BingOriginalDenseMarks (sphereParameter)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

private theorem preimage_solid {a : E} (s : Stage {a} univ) :
    s.chart ⁻¹' s.carrier = closedBall (0:E) 1 := by
  rw [← chart_solid s,s.chart.preimage_image]

/-- The exterior of the actual incoming solid within the original inside
is connected. Radial pushing is done only in the coordinates of that actual
chart and within a larger closed source ball already in the original side. -/
theorem interior_exterior_preconnected {a : E} (s : Stage {a} univ) :
    IsPreconnected (euclideanInside \ s.carrier) := by
  let G := s.chart
  let S := G ⁻¹' euclideanInside
  have hSo : IsOpen S := euclideanInside_isOpen.preimage G.continuous
  have hSc : IsPreconnected S := by
    change IsPreconnected (G ⁻¹' euclideanInside)
    rw [← G.image_symm]
    exact euclideanInside_isConnected.isPreconnected.image G.symm G.symm.continuous.continuousOn
  have hB : closedBall (0:E) 1 ⊆ S := fun z hz =>
    s.inside ((chart_solid s).subset (mem_image_of_mem G hz))
  obtain ⟨δ,hδ,hlarge⟩ := (isCompact_closedBall (0:E) 1).exists_cthickening_subset_open hSo hB
  have hlarge' : closedBall (0:E) (δ+1) ⊆ S := by
    rwa [cthickening_closedBall hδ.le zero_le_one] at hlarge
  let r := δ/2+1
  have hr : 1 < r := by dsimp [r]; linarith
  have hrS : closedBall (0:E) r ⊆ S := fun z hz =>
    hlarge' (closedBall_subset_closedBall (by dsimp [r]; linarith) hz)
  let T := S \ ({0} : Set E)
  have hTc : IsPreconnected T := by
    simpa only [Finset.coe_singleton] using finite_punctures_preconnected hSo hSc ({0} : Finset E)
  let push (x : E) := (max r ‖x‖ / ‖x‖) • x
  have hnon (x : E) (hx : x ∈ T) : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx.2
  have hnorm (x : E) (hx : x ∈ T) : ‖push x‖ = max r ‖x‖ := by
    dsimp [push]
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg (le_trans (by linarith : 0 ≤ r) (le_max_left _ _))
      (norm_nonneg _)),div_mul_cancel₀ _ (hnon x hx)]
  have hcont : ContinuousOn push T := ((continuous_const.max continuous_norm).continuousOn.div
    continuous_norm.continuousOn hnon).smul continuous_id.continuousOn
  have hfix (x : E) (hx : r ≤ ‖x‖) (hn : ‖x‖ ≠ 0) : push x = x := by
    dsimp [push]
    rw [max_eq_right hx,div_self hn,one_smul]
  let C := {z : E | ‖z‖ ∈ Ioc (1:ℝ) r}
  have hC : IsPreconnected C :=
    radial_band_preconnected (I := Ioc 1 r) isPreconnected_Ioc (fun _ hz => one_pos.trans hz.1)
  have hP : IsPreconnected (push '' T) := hTc.image push hcont
  let z := r • (sphereParameter 0).val
  have hzr : ‖z‖ = r := by
    dsimp [z]
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ r),
      mem_sphere_zero_iff_norm.mp (sphereParameter 0).property,mul_one]
  have hzT : z ∈ T := ⟨hrS (mem_closedBall_zero_iff.mpr hzr.le),fun he => by
    have hz0 : z = 0 := he
    rw [hz0,norm_zero] at hzr
    linarith⟩
  have hzC : z ∈ C := by change ‖z‖ ∈ Ioc (1:ℝ) r; rw [hzr]; exact ⟨hr,le_rfl⟩
  have hZone : S \ closedBall (0:E) 1 = push '' T ∪ C := by
    ext x
    constructor
    · intro hx
      have hpos : 1 < ‖x‖ := lt_of_not_ge (fun hn' => hx.2 (mem_closedBall_zero_iff.mpr hn'))
      by_cases h : r ≤ ‖x‖
      · have hh : ‖x‖ ≠ 0 := (one_pos.trans hpos).ne'
        exact Or.inl ⟨x,⟨hx.1,norm_ne_zero_iff.mp hh⟩,hfix x h hh⟩
      · exact Or.inr ⟨hpos,(lt_of_not_ge h).le⟩
    · rintro (⟨y,hy,rfl⟩ | hy)
      · have hge : 1 < ‖push y‖ := by
          rw [hnorm y hy]
          exact hr.trans_le (le_max_left _ _)
        refine ⟨?_,fun hh => (not_le_of_gt hge) (mem_closedBall_zero_iff.mp hh)⟩
        by_cases h : r ≤ ‖y‖
        · rw [hfix y h (hnon y hy)]
          exact hy.1
        · exact hrS (mem_closedBall_zero_iff.mpr (by rw [hnorm y hy,max_eq_left (lt_of_not_ge h).le]))
      · exact ⟨hrS (mem_closedBall_zero_iff.mpr hy.2),fun hh => (not_le_of_gt hy.1) (mem_closedBall_zero_iff.mp hh)⟩
  have hZ : IsPreconnected (S \ closedBall (0:E) 1) := hZone.symm ▸
    IsPreconnected.union z ⟨z,hzT,hfix z hzr.ge (hnon z hzT)⟩ hzC hP hC
  have hI := hZ.image G G.continuous.continuousOn
  have he : G '' (S \ closedBall (0:E) 1) = euclideanInside \ s.carrier := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy.1,fun hm => hy.2 ((preimage_solid s).subset hm)⟩
    · intro hx
      refine ⟨G.symm x,⟨?_,?_⟩,G.apply_symm_apply x⟩
      · change G (G.symm x) ∈ euclideanInside
        simpa only [G.apply_symm_apply] using hx.1
      · intro hz
        exact hx.2 ((chart_solid s).subset ⟨G.symm x,hz,G.apply_symm_apply x⟩)
  exact he ▸ hI

/-- A supporting direction of any actual compact carrier supplies an exterior
ray. This uses no renewed face witness and applies to the last output too. -/
theorem exterior_ray_at_some_frontier {a : E} (s : Stage {a} univ) :
    ∃ x ∈ frontier s.carrier, x ∈ euclideanInside \ {a} ∧
      ∃ v : E, v ≠ 0 ∧ ∀ u ∈ Ioc (0:ℝ) 1, x+u • v ∈ euclideanInside \ s.carrier := by
  let D := s.carrier
  let l : E →L[ℝ] ℝ := EuclideanSpace.proj (0:Fin 3)
  let v₀ : E := EuclideanSpace.single (0:Fin 3) 1
  have hl : l v₀ = 1 := by
    change v₀.ofLp 0 = 1
    simp [v₀,EuclideanSpace.single]
  have hD : D.Nonempty := ⟨a,interior_subset (s.core (mem_singleton a))⟩
  obtain ⟨x,hx,hxmax⟩ := s.pl.isPolyhedron.isCompact.exists_isMaxOn hD l.continuous.continuousOn
  have unit_ray {O : Set E} (hxO : O ∈ 𝓝 x) : ∃ v : E, v ≠ 0 ∧
      ∀ u ∈ Ioc (0:ℝ) 1, x+u • v ∈ O \ D := by
    have hv : 0 < ‖v₀‖ := norm_pos_iff.mpr (fun h => by rw [h,map_zero] at hl; exact zero_ne_one hl)
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hxO
    let k := r/(2*‖v₀‖)
    have hk : 0 < k := div_pos hr (by positivity)
    let v := k • v₀
    have hlv : l v = k := by change l (k • v₀) = k; rw [map_smul,hl,smul_eq_mul,mul_one]
    have hnv : ‖v‖ = r/2 := by
      change ‖k • v₀‖ = _
      rw [norm_smul,Real.norm_of_nonneg hk.le]
      dsimp [k]; field_simp
    refine ⟨v,fun h => by rw [h,map_zero] at hlv; exact hk.ne' hlv.symm,?_⟩
    intro u hu
    refine ⟨hsub (mem_ball.mpr ?_),?_⟩
    · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hu.1.le,hnv]
      exact (mul_le_of_le_one_left (half_pos hr).le hu.2).trans_lt (half_lt_self hr)
    · intro hh
      have hj : l (x+u • v) ≤ l x := hxmax hh
      rw [map_add,map_smul,hlv,smul_eq_mul] at hj
      linarith [mul_pos hu.1 hk]
  have hxI : x ∉ interior D := by
    intro h
    obtain ⟨v,_,hv⟩ := unit_ray (isOpen_interior.mem_nhds h)
    exact (hv 1 ⟨one_pos,le_rfl⟩).2 (interior_subset (hv 1 ⟨one_pos,le_rfl⟩).1)
  have hxW : x ∈ euclideanInside \ {a} :=
    ⟨s.inside hx,fun h => hxI ((mem_singleton_iff.mp h).symm ▸ s.core (mem_singleton a))⟩
  exact ⟨x,⟨subset_closure hx,hxI⟩,hxW,unit_ray (euclideanInside_isOpen.mem_nhds hxW.1)⟩

/-- For any prescribed finite batch, a real successor exists on the actual
incoming ball when the budget is selected from the actual work region.
Already hit tasks stay hit. These explicit bills generally do not shrink. -/
theorem original_serves_arbitrary_finite_batch {a : E} {Ω : Set E} (s : Stage {a} univ)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) (B : Finset (Set E))
    (hB : ∀ O ∈ B, (O ∩ euclideanInside).Nonempty) :
    let α := 2*(diam euclideanTile+1)
    let β := 2*(diam (s.chart.symm '' euclideanTile)+1)
    ∃ (t : Stage {a} univ) (_b : ActualPaidBlock Ω (euclideanInside \ {a}) s t α β),
      s.carrier ⊂ t.carrier ∧ ∀ O ∈ B, (O ∩ t.carrier).Nonempty := by
  classical
  let W := euclideanInside \ ({a} : Set E)
  let V := euclideanInside \ s.carrier
  let α := 2*(diam euclideanTile+1)
  let β := 2*(diam (s.chart.symm '' euclideanTile)+1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hWo : IsOpen W := euclideanInside_isOpen.sdiff isClosed_singleton
  have hVo : IsOpen V := euclideanInside_isOpen.sdiff s.pl.isPolyhedron.isClosed
  have hvw : V ⊆ W \ s.carrier := fun z hz =>
    ⟨⟨hz.1,fun h => hz.2 ((mem_singleton_iff.mp h).symm ▸ interior_subset (s.core (mem_singleton a)))⟩,hz.2⟩
  obtain ⟨x,hx,hxW,v,hv,ray⟩ := exterior_ray_at_some_frontier s
  let B' := B.filter (fun O => Disjoint O s.carrier)
  have hB' : ∀ O ∈ B', (O ∩ V).Nonempty := by
    intro O hO
    obtain ⟨h₀,h₁⟩ := Finset.mem_filter.mp hO
    obtain ⟨y,hy,hU⟩ := hB O h₀
    exact ⟨y,hy,hU,disjoint_left.mp h₁ hy⟩
  have subT : W ⊆ euclideanTile := fun z hz => interior_subset (euclideanInside_eq_interior ▸ hz.1)
  have hf : ∀ x ∈ W, ∀ y ∈ W, dist x y < α/2 := by
    intro u hu y hy
    have hh := dist_le_diam_of_mem euclideanTile_isCompact.isBounded (subT hu) (subT hy)
    dsimp [α]; linarith
  have hi : ∀ x ∈ W, ∀ y ∈ W, dist (s.chart.symm x) (s.chart.symm y) < β/2 := by
    intro u hu y hy
    have hh := dist_le_diam_of_mem (euclideanTile_isCompact.image s.chart.symm.continuous).isBounded
      (mem_image_of_mem s.chart.symm (subT hu)) (mem_image_of_mem s.chart.symm (subT hy))
    dsimp [β]; linarith
  have wall : W ⊆ (euclideanInside ∩ univ) \ {a} := fun z hz => ⟨⟨hz.1,mem_univ _⟩,hz.2⟩
  obtain ⟨t,b,inc,hr⟩ := serve_finite_open_tasks s hΩ heΩ hWo wall hVo
    (interior_exterior_preconnected s) hvw hx hxW v hv ray B' hB' hα hβ hf hi
  refine ⟨t,b,inc,?_⟩
  intro O hO
  by_cases hd : Disjoint O s.carrier
  · obtain ⟨z,hz,hc⟩ := hr O (Finset.mem_filter.mpr ⟨hO,hd⟩)
    exact ⟨z,hz,interior_subset hc⟩
  · obtain ⟨z,hz,hs⟩ := not_disjoint_iff.mp hd
    exact ⟨z,hz,inc.le hs⟩

end RauzyN4.BingOriginalFiniteTaskBatch


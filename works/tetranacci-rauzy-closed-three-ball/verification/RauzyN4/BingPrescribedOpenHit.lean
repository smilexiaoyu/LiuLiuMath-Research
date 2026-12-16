import RauzyN4.BingPairedOpenPocket

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPrescribedOpenHit
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection
open BingBridgeEndpointDisks BingPairedOpenPocket BingRenewableFace
open BingOriginalDenseMarks (sphereParameter)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- A charged block with the real physical and source modifications.
The inverse gain refers to the original boundary and its actual inverse images. -/
structure ActualPaidBlock {a : E} (Ω W : Set E) (s t : Stage {a} univ) (α β : ℝ) where
  physical : E ≃ₜ E
  source : E ≃ₜ E
  physicalPL : IsPLHomeomorphOn physical univ univ
  sourcePL : IsPLHomeomorphOn source univ univ
  physicalFix : EqOn physical id Wᶜ
  sourceFix : EqOn source id (((s.chart.trans physical) ⁻¹' Ω) \ closedBall (0:E) 1)ᶜ
  carrier : t.carrier = physical '' s.carrier
  chart : t.chart = source.symm.trans (s.chart.trans physical)
  closedFix : EqOn t.chart (s.chart.trans physical) (closedBall (0:E) 1)
  forward : ∀ x, dist (t.chart x) (s.chart x) < α
  inverse : ∀ y, dist (t.chart.symm y) (s.chart.symm y) < β
  inverseGain : ∃ c > 0, ∀ p : S2,
    dist (t.chart.symm (e p)) p.val + c ≤ dist (s.chart.symm (e p)) p.val

/-- Once the physical change has been constructed, construct the source
correction in the actual first output's coordinates and pay the two bills. -/
theorem charge_supported_output {a : E} {Ω W : Set E} (s : Stage {a} univ)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) (hWU : W ⊆ (euclideanInside ∩ univ) \ {a})
    (P : E ≃ₜ E) (hP : IsPLHomeomorphOn P univ univ) (hfix : EqOn P id Wᶜ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hf : ∀ x ∈ W, ∀ y ∈ W, dist x y < α/2)
    (hi : ∀ x ∈ W, ∀ y ∈ W, dist (s.chart.symm x) (s.chart.symm y) < β/2) :
    ∃ (t : Stage {a} univ) (b : ActualPaidBlock Ω W s t α β), b.physical = P := by
  obtain ⟨hp,hip⟩ := supported_pair_bill s.chart P hfix (half_pos hα) (half_pos hβ) hf hi
  let L := s.chart.trans P
  have hPU : EqOn P id ((euclideanInside ∩ univ) \ {a})ᶜ :=
    hfix.mono (compl_subset_compl.mpr hWU)
  have hLU : L '' sphere (0:E) 1 ⊆ euclideanInside := by
    rintro _ ⟨x,hx,rfl⟩
    apply stays P (hfix.mono (compl_subset_compl.mpr (hWU.trans (fun _ hz => hz.1.1))))
    exact s.inside (s.pl.isPolyhedron.isClosed.frontier_subset (s.boundary.subset (mem_image_of_mem s.chart hx)))
  have hpre : L.symm '' range e ⊆ L ⁻¹' Ω := by
    rintro _ ⟨x,hx,rfl⟩
    change L (L.symm x) ∈ Ω
    rw [L.apply_symm_apply]
    exact heΩ hx
  obtain ⟨J,c,hc,hJ,hJfix,hclosed,hfj,hij,hgain⟩ :=
    BingCompactPLAdvance.inverse_compact_step L hLU (hΩ.preimage L.continuous) hpre
      (half_pos hα) (half_pos hβ)
  have hJball : EqOn J id (closedBall (0:E) 1) := fun _ hx => hJfix (fun h => h.2 hx)
  let t := transferredStage s P J hP hPU hJball
  refine ⟨t,⟨P,J,hP,hJ,hfix,hJfix,rfl,rfl,hclosed,?_,?_,⟨c,hc,?_⟩⟩,rfl⟩
  · intro x
    have h₀ : dist (L x) (s.chart x) < α/2 := hp x
    have h₁ : dist (t.chart x) (L x) < α/2 := hfj x
    exact (dist_triangle _ (L x) _).trans_lt (by linarith)
  · intro y
    have h₀ : dist (L.symm y) (s.chart.symm y) < β/2 := hip y
    have h₁ : dist (t.chart.symm y) (L.symm y) < β/2 := hij y
    exact (dist_triangle _ (L.symm y) _).trans_lt (by linarith)
  · intro p
    have he : e p ∉ W := fun h => actualComplementPair.left_subset_compl (hWU h).1.1
      (boundaryEmbedding_range.subset (mem_range_self p))
    have hh : P (e p) = e p := hfix he
    have hL : L.symm (e p) = s.chart.symm (e p) := congrArg s.chart.symm (P.symm_apply_eq.mpr hh.symm)
    exact hL ▸ hgain p

/-- A declared reachable component meeting a previously selected open target
supports a single actual charged increase starting at the given frontier.
The returned disk and arc belong to the same incoming geometry. -/
theorem serve_in_open_region {a : E} {Ω W V O : Set E} (s : Stage {a} univ)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    (hW : IsOpen W) (hWU : W ⊆ (euclideanInside ∩ univ) \ {a})
    (hV : IsOpen V) (hconn : IsPreconnected V) (hVW : V ⊆ W \ s.carrier)
    {x : E} (hx : x ∈ frontier s.carrier) (hxW : x ∈ W)
    (v : E) (hv : v ≠ 0) (ray : ∀ t ∈ Ioc (0:ℝ) 1, x+t • v ∈ V)
    (hit : (O ∩ V).Nonempty) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hf : ∀ x ∈ W, ∀ y ∈ W, dist x y < α/2)
    (hi : ∀ x ∈ W, ∀ y ∈ W, dist (s.chart.symm x) (s.chart.symm y) < β/2) :
    ∃ (q : E) (t : Stage {a} univ) (_b : ActualPaidBlock Ω W s t α β)
      (g : ℝ → E) (A : EndpointDisk (frontier s.carrier) x),
      q ∈ O ∧ q ∉ s.carrier ∧ q ∈ interior t.carrier ∧ s.carrier ⊂ t.carrier ∧
      IsPLHomeomorphOn g (Icc 0 1) (g '' Icc 0 1) ∧
      g 0 = x ∧ g 1 = q ∧ g '' Icc 0 1 ⊆ W ∧
      (g '' Icc 0 1) ∩ s.carrier = {x} ∧ A.disk ⊆ W ∧ x ∈ A.relativeInterior := by
  obtain ⟨q,hqO,hqV⟩ := hit
  obtain ⟨P,g,A,hP,hfix,inc,hqI,hg,h0,h1,hgW,hmeet,hAW,hAt⟩ :=
    capture_from_ray s hW hV hconn hVW hx hxW hqV v hv ray
  obtain ⟨t,b,hb⟩ := charge_supported_output s hΩ heΩ hWU P hP hfix hα hβ hf hi
  have heq : t.carrier = P '' s.carrier := by rw [b.carrier,hb]
  have hqIt : q ∈ interior t.carrier := heq.symm ▸ hqI
  have hinc : s.carrier ⊆ t.carrier := heq.symm ▸ inc
  refine ⟨q,t,b,g,A,hqO,(hVW hqV).2,hqIt,
    (Set.ssubset_iff_of_subset hinc).mpr ⟨q,interior_subset hqIt,(hVW hqV).2⟩,
    hg,h0,h1,hgW,hmeet,hAW,hAt⟩

/-- Around the actual face choose one paired-size working ball. Every
specified target meeting its open exterior cap can then be served with a
literal attachment disk and an embedded PL access arc. -/
theorem chosen_face_region {a : E} (f : FaceStage a) {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let x := f.s.chart (sphereParameter f.i).val
    ∃ (W V : Set E), IsOpen W ∧ IsOpen V ∧ V.Nonempty ∧ V ⊆ W \ f.s.carrier ∧
      W ⊆ euclideanInside \ {a} ∧ diam W < α/2 ∧ diam (f.s.chart.symm '' W) < β/2 ∧
      ∀ O : Set E, (O ∩ V).Nonempty →
        ∃ (q : E) (t : Stage {a} univ) (_b : ActualPaidBlock Ω W f.s t α β)
          (g : ℝ → E) (A : EndpointDisk (frontier f.s.carrier) x),
          q ∈ O ∧ q ∉ f.s.carrier ∧ q ∈ interior t.carrier ∧ f.s.carrier ⊂ t.carrier ∧
          IsPLHomeomorphOn g (Icc 0 1) (g '' Icc 0 1) ∧
          g 0 = x ∧ g 1 = q ∧ g '' Icc 0 1 ⊆ W ∧
          (g '' Icc 0 1) ∩ f.s.carrier = {x} ∧ A.disk ⊆ W ∧ x ∈ A.relativeInterior := by
  let x := f.s.chart (sphereParameter f.i).val
  let p := e (sphereParameter f.i)
  have hxfr : x ∈ frontier f.s.carrier := f.s.boundary.subset (mem_image_of_mem f.s.chart (sphereParameter f.i).property)
  have hxU : x ∈ euclideanInside := f.s.inside (f.s.pl.isPolyhedron.isClosed.frontier_subset hxfr)
  have hxa : x ∉ ({a} : Set E) := fun h => hxfr.2 ((mem_singleton_iff.mp h).symm ▸ f.s.core (mem_singleton a))
  have hor : IsOpen (f.V ∩ (euclideanInside \ {a})) :=
    f.openV.inter (euclideanInside_isOpen.sdiff isClosed_singleton)
  obtain ⟨r,hr,hrsub,hdiam,hidi,hd,hi⟩ := choose_work_ball f.s.chart (x := x)
    (hor.mem_nhds ⟨f.memV,hxU,hxa⟩) (half_pos hα) (half_pos hβ)
  let W := ball x r
  let V := W ∩ {y : E | f.l x < f.l y}
  have hV : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const f.l.continuous)
  have hVconv : Convex ℝ V := (convex_ball x r).inter (convex_halfSpace_gt f.l.toLinearMap.isLinear (f.l x))
  have hVW : V ⊆ W \ f.s.carrier := fun y hy =>
    ⟨hy.1,fun hc => (not_le_of_gt hy.2) ((f.face y (hrsub hy.1).1).mp hc)⟩
  let w := p-x
  have hw : 0 < f.l w := by rw [map_sub]; exact sub_pos.mpr f.outward
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr (fun h => by rw [h,map_zero] at hw; exact (lt_irrefl _) hw)
  let k := r/(2*‖w‖)
  have hk : 0 < k := div_pos hr (by positivity)
  let v := k • w
  have hval : f.l v = k * f.l w := by rw [map_smul,smul_eq_mul]
  have hvpos : 0 < f.l v := hval ▸ mul_pos hk hw
  have hv : v ≠ 0 := fun h => by rw [h,map_zero] at hvpos; exact (lt_irrefl _) hvpos
  have hnorm : ‖v‖ = r/2 := by
    change ‖k • w‖ = _
    rw [norm_smul,Real.norm_of_nonneg hk.le]
    change r/(2*‖w‖)*‖w‖ = r/2
    field_simp
  have ray (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) : x+u • v ∈ V := by
    refine ⟨?_,?_⟩
    · apply mem_ball.mpr
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hu.1.le,hnorm]
      exact (mul_le_of_le_one_left (half_pos hr).le hu.2).trans_lt (half_lt_self hr)
    · change f.l x < f.l (x+u • v)
      rw [map_add,map_smul,smul_eq_mul]
      linarith [mul_pos hu.1 hvpos]
  refine ⟨W,V,isOpen_ball,hV,⟨x+(1:ℝ) • v,ray 1 ⟨one_pos,le_rfl⟩⟩,hVW,
    hrsub.trans inter_subset_right,hdiam,hidi,?_⟩
  intro O hit
  have hWU : W ⊆ (euclideanInside ∩ univ) \ {a} :=
    fun y hy => ⟨⟨(hrsub hy).2.1,mem_univ _⟩,(hrsub hy).2.2⟩
  exact serve_in_open_region f.s hΩ heΩ isOpen_ball hWU hV hVconv.isPreconnected hVW
    hxfr (mem_ball_self hr) v hv ray hit hα hβ hd hi

/-- An actual member of any fixed basis can be declared before the physical or
source modifications. The chosen member is entirely unhit by the seed. -/
theorem original_serves_basis_member {a : E} (ha : a ∈ euclideanInside) {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {𝓑 : Set (Set E)}
    (h𝓑 : IsTopologicalBasis 𝓑) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (f : FaceStage a) (O W : Set E), O ∈ 𝓑 ∧ O.Nonempty ∧
      O ⊆ euclideanInside ∧ Disjoint O f.s.carrier ∧
      diam W < α/2 ∧ diam (f.s.chart.symm '' W) < β/2 ∧
      ∃ (q : E) (t : Stage {a} univ) (_b : ActualPaidBlock Ω W f.s t α β)
        (g : ℝ → E) (A : EndpointDisk (frontier f.s.carrier) (f.s.chart (sphereParameter f.i).val)),
        q ∈ O ∧ q ∈ interior t.carrier ∧ f.s.carrier ⊂ t.carrier ∧
        IsPLHomeomorphOn g (Icc 0 1) (g '' Icc 0 1) ∧ g 0 = f.s.chart (sphereParameter f.i).val ∧
        g 1 = q ∧ g '' Icc 0 1 ⊆ W ∧ (g '' Icc 0 1) ∩ f.s.carrier = {g 0} ∧
        A.disk ⊆ W ∧ g 0 ∈ A.relativeInterior := by
  obtain ⟨f⟩ := original_face_seed ha
  obtain ⟨W,V,_,hV,⟨x,hx⟩,hVW,hW,hD,hI,serve⟩ := chosen_face_region f hΩ heΩ hα hβ
  obtain ⟨O,hO,hxO,hOV⟩ := h𝓑.exists_subset_of_mem_open hx hV
  have Osub := hOV.trans hVW
  obtain ⟨q,t,b,g,A,hq,_,hqI,inc,hg,h0,h1,hs,hm,haW,hat⟩ := serve O ⟨x,hxO,hx⟩
  refine ⟨f,O,W,hO,⟨x,hxO⟩,fun y hy => (hW (Osub hy).1).1,
    disjoint_left.mpr (fun y hy => (Osub hy).2),hD,hI,q,t,b,g,A,hq,hqI,inc,hg,h0,h1,hs,?_,haW,?_⟩
  · rwa [h0]
  · rwa [h0]

end RauzyN4.BingPrescribedOpenHit


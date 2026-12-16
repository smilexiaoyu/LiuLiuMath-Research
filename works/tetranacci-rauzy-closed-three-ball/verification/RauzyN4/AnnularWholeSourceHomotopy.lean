import RauzyN4.AnnularNormalizationGluing

/-!
The actual chart perturbation has a homotopy on the whole original source,
with the distinguished target copy and boundary wall preserved at every
time.  This is the homotopy required for lifting an annulus through an
adjacent covering; it is not merely a homotopy of the boundary loops.
-/

noncomputable section
open Set Topology Classical Metric
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

universe u

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_whole_source_homotopy_of_chart_perturbation
    (D D' : FiniteSurfaceMap M) {BdM B C V : Set M} {ε δ : ℝ}
    (hproper : D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C)
    (hbuffer : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hVec : V ⊆ ec.source)
    (hCchart : ∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x))
    (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)
    (Rc Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Nb : Set (EuclideanSpace ℝ (Fin 2))}
    (hRfin : Rc.faces.Finite) (hRV : Rc.space ⊆ (⇑D) ⁻¹' V)
    (hΩ : IsOpen Ω) (hΩR : D.domain ∩ Ω ⊆ Rc.space) (hNb : IsOpen Nb)
    (hNbfr : Rc.space \ Ω ⊆ Nb) (hNbA : Rc.space ∩ Nb ⊆ Ac.space)
    (Rs : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hsmall : ∀ x ∈ Rc.space, dist (simplicialMap Rs φ x) (ec (D x)) < ε)
    (hfrozen : EqOn (simplicialMap Rs φ) (fun x => ec (D x)) Ac.space)
    (hpnonneg : ∀ x ∈ Rc.space, 0 ≤ ℓ (simplicialMap Rs φ x))
    (hpzero : ∀ x ∈ Rc.space, ℓ (simplicialMap Rs φ x) = 0 ↔ x ∈ frontier D.domain)
    (hchartbuf : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < ε → z ∈ ⇑ec '' V)
    (hbdbuf : ∀ x ∈ Rc.space ∩ frontier D.domain, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < ε → ec.symm z ∈ BdM → B ∈ 𝓝[BdM] (ec.symm z))
    (hδ : 0 < δ)
    (hmetricbuf : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < ε → dist (ec.symm z) (D x) < δ)
    (hdom' : D'.domain = D.domain)
    (hglue : EqOn (⇑D') (fun x => ec.symm (simplicialMap Rs φ x)) Rc.space)
    (hglueoff : EqOn (⇑D') (⇑D) Rc.spaceᶜ) :
    ∃ H : C(unitInterval × D.domain, M),
      (∀ x : D.domain, H (0, x) = D x) ∧
      (∀ x : D.domain, H (1, x) = D' x) ∧
      (∀ q, (q.2 : EuclideanSpace ℝ (Fin 2)) ∉ Rc.space → H q = D q.2) ∧
      (∀ q, H q ∈ C) ∧
      (∀ q, H q ∈ BdM ↔ (q.2 : EuclideanSpace ℝ (Fin 2)) ∈ frontier D.domain) ∧
      (∀ q, (q.2 : EuclideanSpace ℝ (Fin 2)) ∈ frontier D.domain → B ∈ 𝓝[BdM] (H q)) ∧
      ∀ q, dist (H q) (D q.2) < δ := by
  have hdom_sub : D.domain ⊆ D.domain := Subset.rfl
  have _ : Finite Rc.faces := hRfin.to_subtype
  have hRc_poly : IsPolyhedron Rc.space := isPolyhedron_space Rc
  have hRc_closed : IsClosed Rc.space := hRc_poly.isClosed
  have hD_cont : Continuous (fun p : unitInterval × D.domain => D p.2.1) :=
    (continuousOn_iff_continuous_domRestrict.mp D.continuousOn).comp continuous_snd
  have hD'dom_cont : Continuous (fun x : D.domain => D' x.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      (D'.continuousOn.mono (hdom'.symm ▸ hdom_sub))
  have hD'_cont : Continuous (fun p : unitInterval × D.domain => D' p.2.1) :=
    hD'dom_cont.comp continuous_snd
  have hD'ec : ∀ x ∈ Rc.space, ec (D' x) = simplicialMap Rs φ x := by
    intro x hxR
    let w := simplicialMap Rs φ x
    have hw : dist w (ec (D x)) < ε := hsmall x hxR
    have hwV : w ∈ ec '' V := hchartbuf x hxR w hw
    obtain ⟨y, hyV, hyw⟩ := hwV
    have hysrc : y ∈ ec.source := hVec hyV
    have hy_eq : ec.symm w = y := by rw [← hyw, ec.left_inv hysrc]
    have hg := hglue hxR
    dsimp only at hg
    calc ec (D' x) = ec (ec.symm w) := by rw [hg]
      _ = ec y := by rw [hy_eq]
      _ = w := hyw
  let Z : unitInterval × D.domain → EuclideanSpace ℝ (Fin 3) := fun ⟨t, x⟩ =>
    (1 - (t : ℝ)) • ec (D x.1) + (t : ℝ) • ec (D' x.1)
  let Hfun : unitInterval × D.domain → M := fun ⟨t, x⟩ =>
    if x.1 ∈ Rc.space then
      ec.symm (Z ⟨t, x⟩)
    else
      D x.1
  have hπ_cont : Continuous (fun p : unitInterval × D.domain => p.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hU_open : IsOpen {p : unitInterval × D.domain | p.2.1 ∈ Ω} :=
    hΩ.preimage hπ_cont
  have hV_open : IsOpen {p : unitInterval × D.domain | p.2.1 ∈ Rc.spaceᶜ ∪ Nb} :=
    (hRc_closed.isOpen_compl.union hNb).preimage hπ_cont
  have hUV : {p : unitInterval × D.domain | p.2.1 ∈ Ω} ∪
      {p : unitInterval × D.domain | p.2.1 ∈ Rc.spaceᶜ ∪ Nb} = univ := by
    ext ⟨t, x⟩
    simp only [mem_union, mem_ofPred_eq, mem_compl_iff, mem_univ, iff_true]
    by_cases hxΩ : x.1 ∈ Ω
    · exact Or.inl hxΩ
    · right
      by_cases hxR : x.1 ∈ Rc.space
      · right
        exact hNbfr ⟨hxR, hxΩ⟩
      · left
        exact hxR
  have hcontV :
      ContinuousOn Hfun {p : unitInterval × D.domain | p.2.1 ∈ Rc.spaceᶜ ∪ Nb} := by
    refine hD_cont.continuousOn.congr fun ⟨t, x⟩ hp => ?_
    dsimp [Hfun]
    by_cases hxR : x.1 ∈ Rc.space
    · have hxNb : x.1 ∈ Nb := by
        rcases hp with h1 | h2
        · exact absurd hxR h1
        · exact h2
      have hxA : x.1 ∈ Ac.space := hNbA ⟨hxR, hxNb⟩
      have hfroz : simplicialMap Rs φ x.1 = ec (D x.1) := hfrozen hxA
      have hxV : D x.1 ∈ V := hRV hxR
      have hxsrc : D x.1 ∈ ec.source := hVec hxV
      have hxD' : D' x.1 = D x.1 := by
        have := hglue hxR
        dsimp only at this
        rw [hfroz] at this
        rw [this, ec.left_inv hxsrc]
      rw [if_pos hxR]
      dsimp [Z]
      rw [hxD']
      have hcomb : (1 - (t : ℝ)) • ec (D x.1) + (t : ℝ) • ec (D x.1) = ec (D x.1) := by
        rw [← add_smul]
        have : 1 - (t : ℝ) + (t : ℝ) = 1 := sub_add_cancel 1 (t : ℝ)
        rw [this, one_smul]
      rw [hcomb, ec.left_inv hxsrc]
    · rw [if_neg hxR]
  have hU_sub : ∀ p : unitInterval × D.domain, p.2.1 ∈ Ω → p.2.1 ∈ Rc.space :=
    fun p hp => hΩR ⟨hdom_sub p.2.2, hp⟩
  have hU_mapsD : MapsTo (fun p : unitInterval × D.domain => D p.2.1)
      {p | p.2.1 ∈ Ω} ec.source :=
    fun p hp => hVec (hRV (hU_sub p hp))
  have hU_mapsD' : MapsTo (fun p : unitInterval × D.domain => D' p.2.1)
      {p | p.2.1 ∈ Ω} ec.source := by
    intro p hp
    have hxR := hU_sub p hp
    have hg := hglue hxR
    dsimp only at hg
    let w := simplicialMap Rs φ p.2.1
    have hw : dist w (ec (D p.2.1)) < ε := hsmall p.2.1 hxR
    have hwV : w ∈ ec '' V := hchartbuf p.2.1 hxR w hw
    obtain ⟨y, hyV, hyw⟩ := hwV
    have hysrc : y ∈ ec.source := hVec hyV
    have hy_eq : ec.symm w = y := by rw [← hyw, ec.left_inv hysrc]
    dsimp only
    rw [hg, hy_eq]
    exact hysrc
  have hD_ec_cont : ContinuousOn (fun p : unitInterval × D.domain => ec (D p.2.1))
      {p | p.2.1 ∈ Ω} :=
    ec.continuousOn.comp hD_cont.continuousOn hU_mapsD
  have hD'_ec_cont : ContinuousOn (fun p : unitInterval × D.domain => ec (D' p.2.1))
      {p | p.2.1 ∈ Ω} :=
    ec.continuousOn.comp hD'_cont.continuousOn hU_mapsD'
  have ht1_cont : Continuous (fun p : unitInterval × D.domain => 1 - (p.1 : ℝ)) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  have ht2_cont : Continuous (fun p : unitInterval × D.domain => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hZ1_cont : ContinuousOn (fun p : unitInterval × D.domain =>
      (1 - (p.1 : ℝ)) • ec (D p.2.1)) {p | p.2.1 ∈ Ω} :=
    ht1_cont.continuousOn.smul hD_ec_cont
  have hZ2_cont : ContinuousOn (fun p : unitInterval × D.domain =>
      (p.1 : ℝ) • ec (D' p.2.1)) {p | p.2.1 ∈ Ω} :=
    ht2_cont.continuousOn.smul hD'_ec_cont
  have hZ_cont : ContinuousOn Z {p | p.2.1 ∈ Ω} := hZ1_cont.add hZ2_cont
  have hZ_target : MapsTo Z {p | p.2.1 ∈ Ω} ec.target := by
    intro ⟨t, x⟩ hp
    have hxR : x.1 ∈ Rc.space := hU_sub ⟨t, x⟩ hp
    dsimp [Z]
    rw [hD'ec x.1 hxR]
    let w := simplicialMap Rs φ x.1
    have hw : dist w (ec (D x.1)) < ε := hsmall x.1 hxR
    have hε_pos : 0 < ε := dist_nonneg.trans_lt hw
    have hm1 : ec (D x.1) ∈ Metric.ball (ec (D x.1)) ε := Metric.mem_ball_self hε_pos
    have hm2 : w ∈ Metric.ball (ec (D x.1)) ε :=
      Metric.mem_ball.mpr (dist_comm w (ec (D x.1)) ▸ hw)
    have ha : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hb : 0 ≤ (t : ℝ) := t.2.1
    have hab : 1 - (t : ℝ) + (t : ℝ) = 1 := sub_add_cancel 1 (t : ℝ)
    have hmem_ball := convex_ball (ec (D x.1)) ε hm1 hm2 ha hb hab
    have hdist : dist ((1 - (t : ℝ)) • ec (D x.1) + (t : ℝ) • w) (ec (D x.1)) < ε := by
      have := Metric.mem_ball.mp hmem_ball
      rwa [dist_comm] at this
    have hzV := hchartbuf x.1 hxR _ hdist
    obtain ⟨y, hyV, hyz⟩ := hzV
    have hysrc : y ∈ ec.source := hVec hyV
    rw [← hyz]
    exact ec.map_source hysrc
  have hcontU : ContinuousOn Hfun {p : unitInterval × D.domain | p.2.1 ∈ Ω} := by
    have h_eq : EqOn Hfun (fun p => ec.symm (Z p)) {p | p.2.1 ∈ Ω} := by
      intro ⟨t, x⟩ hp
      have hxR : x.1 ∈ Rc.space := hU_sub ⟨t, x⟩ hp
      dsimp [Hfun]
      rw [if_pos hxR]
    refine (ec.continuousOn_symm.comp hZ_cont hZ_target).congr (fun p hp => h_eq hp)
  have hcont_univ : ContinuousOn Hfun univ := by
    rw [← hUV]
    exact hcontU.union_of_isOpen hcontV hU_open hV_open
  have hHcont : Continuous Hfun := continuousOn_univ.mp hcont_univ
  let H : ContinuousMap (unitInterval × D.domain) M := ⟨Hfun, hHcont⟩
  have hH0 : ∀ x : D.domain, H (0, x) = D x := by
    intro x
    change Hfun (0, x) = D x
    dsimp [Hfun]
    by_cases hxR : x.1 ∈ Rc.space
    · rw [if_pos hxR]
      dsimp [Z]
      have hcomb : (1 - (0 : ℝ)) • ec (D x.1) + (0 : ℝ) • ec (D' x.1) = ec (D x.1) := by
        rw [sub_zero, one_smul, zero_smul, add_zero]
      rw [hcomb]
      have hxV : D x.1 ∈ V := hRV hxR
      have hxsrc : D x.1 ∈ ec.source := hVec hxV
      exact ec.left_inv hxsrc
    · rw [if_neg hxR]
  have hH1 : ∀ x : D.domain, H (1, x) = D' x := by
    intro x
    change Hfun (1, x) = D' x
    dsimp [Hfun]
    by_cases hxR : x.1 ∈ Rc.space
    · rw [if_pos hxR]
      dsimp [Z]
      have hcomb : (1 - (1 : ℝ)) • ec (D x.1) + (1 : ℝ) • ec (D' x.1) = ec (D' x.1) := by
        rw [sub_self, zero_smul, zero_add, one_smul]
      rw [hcomb]
      have hg := hglue hxR
      dsimp only at hg
      let w := simplicialMap Rs φ x.1
      have hw : dist w (ec (D x.1)) < ε := hsmall x.1 hxR
      have hwV : w ∈ ec '' V := hchartbuf x.1 hxR w hw
      obtain ⟨y, hyV, hyw⟩ := hwV
      have hysrc : y ∈ ec.source := hVec hyV
      have hy_eq : ec.symm w = y := by rw [← hyw, ec.left_inv hysrc]
      rw [hg, hy_eq]
      exact ec.left_inv hysrc
    · rw [if_neg hxR]
      exact (hglueoff hxR).symm
  have hZdist : ∀ (t : unitInterval) (x : D.domain), (x : EuclideanSpace ℝ (Fin 2)) ∈ Rc.space →
      dist (Z (t, x)) (ec (D x)) < ε := by
    intro t x hxR
    dsimp only [Z]
    rw [hD'ec x.1 hxR]
    have hw := hsmall x.1 hxR
    have hεpos : 0 < ε := dist_nonneg.trans_lt hw
    have hm1 : ec (D x.1) ∈ Metric.ball (ec (D x.1)) ε := Metric.mem_ball_self hεpos
    have hm2 : simplicialMap Rs φ x.1 ∈ Metric.ball (ec (D x.1)) ε :=
      Metric.mem_ball.mpr hw
    have hmem := convex_ball (ec (D x.1)) ε hm1 hm2
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
    exact Metric.mem_ball.mp hmem
  have hmodel : ∀ (t : unitInterval) (x : D.domain), (x : EuclideanSpace ℝ (Fin 2)) ∈ Rc.space →
      H (t, x) ∈ ec.source ∧ ec (H (t, x)) = Z (t, x) := by
    intro t x hxR
    obtain ⟨y, hyV, hyz⟩ := hchartbuf x.1 hxR _ (hZdist t x hxR)
    have hys := hVec hyV
    have hHeq : H (t, x) = y := by
      change Hfun (t, x) = y
      dsimp only [Hfun]
      rw [if_pos hxR, ← hyz, ec.left_inv hys]
    exact ⟨hHeq.symm ▸ hys, (congrArg ec hHeq).trans hyz⟩
  have hzeroOld : ∀ x : D.domain, (x : EuclideanSpace ℝ (Fin 2)) ∈ Rc.space →
      (ℓ (ec (D x)) = 0 ↔ (x : EuclideanSpace ℝ (Fin 2)) ∈ frontier D.domain) := by
    intro x hxR
    rw [← hBdchart _ (hVec (hRV hxR))]
    constructor
    · intro hxB
      have h : (x : EuclideanSpace ℝ (Fin 2)) ∈ D.domain ∩ (⇑D) ⁻¹' BdM := ⟨x.2, hxB⟩
      rwa [hproper] at h
    · intro hxfr
      have h : (x : EuclideanSpace ℝ (Fin 2)) ∈ D.domain ∩ (⇑D) ⁻¹' BdM := hproper.symm ▸ hxfr
      exact h.2
  have hheight : ∀ (t : unitInterval) (x : D.domain), (x : EuclideanSpace ℝ (Fin 2)) ∈ Rc.space →
      ℓ (Z (t, x)) = (1 - (t : ℝ)) * ℓ (ec (D x)) + (t : ℝ) * ℓ (simplicialMap Rs φ x) := by
    intro t x hxR
    dsimp only [Z]
    rw [hD'ec x.1 hxR, map_add, map_smul, map_smul]
    rfl
  have hcopy : ∀ q, H q ∈ C := by
    rintro ⟨t, x⟩
    by_cases hxR : (x : EuclideanSpace ℝ (Fin 2)) ∈ Rc.space
    · obtain ⟨hHs, hHcoord⟩ := hmodel t x hxR
      apply (hCchart _ hHs).mpr
      rw [hHcoord, hheight t x hxR]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2)
        ((hCchart _ (hVec (hRV hxR))).mp (hmapC x.2)))
        (mul_nonneg t.2.1 (hpnonneg x.1 hxR))
    · change Hfun (t, x) ∈ C
      simpa only [Hfun, if_neg hxR] using hmapC x.2
  have hstrict : ∀ q, H q ∈ BdM ↔ (q.2 : EuclideanSpace ℝ (Fin 2)) ∈ frontier D.domain := by
    rintro ⟨t, x⟩
    by_cases hxR : (x : EuclideanSpace ℝ (Fin 2)) ∈ Rc.space
    · obtain ⟨hHs, hHcoord⟩ := hmodel t x hxR
      rw [hBdchart _ hHs, hHcoord, hheight t x hxR]
      by_cases hxfr : (x : EuclideanSpace ℝ (Fin 2)) ∈ frontier D.domain
      · rw [(hzeroOld x hxR).mpr hxfr, (hpzero x.1 hxR).mpr hxfr]
        simp only [mul_zero, add_zero, hxfr, iff_true]
      · have hα : 0 < ℓ (ec (D x)) := lt_of_le_of_ne
          ((hCchart _ (hVec (hRV hxR))).mp (hmapC x.2))
          (Ne.symm (fun hz => hxfr ((hzeroOld x hxR).mp hz)))
        have hβ : 0 < ℓ (simplicialMap Rs φ x) := lt_of_le_of_ne (hpnonneg x.1 hxR)
          (Ne.symm (fun hz => hxfr ((hpzero x.1 hxR).mp hz)))
        have hpos : 0 < (1 - (t : ℝ)) * ℓ (ec (D x)) + (t : ℝ) * ℓ (simplicialMap Rs φ x) := by
          by_cases ht : (t : ℝ) = 0
          · simpa only [ht, sub_zero, one_mul, zero_mul, add_zero] using hα
          · exact add_pos_of_nonneg_of_pos
              (mul_nonneg (sub_nonneg.mpr t.2.2) hα.le)
              (mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm ht)) hβ)
        exact iff_of_false (ne_of_gt hpos) hxfr
    · change Hfun (t, x) ∈ BdM ↔ _
      simp only [Hfun, if_neg hxR]
      constructor
      · intro hxB
        have h : (x : EuclideanSpace ℝ (Fin 2)) ∈ D.domain ∩ (⇑D) ⁻¹' BdM := ⟨x.2, hxB⟩
        rwa [hproper] at h
      · intro hxfr
        have h : (x : EuclideanSpace ℝ (Fin 2)) ∈ D.domain ∩ (⇑D) ⁻¹' BdM := hproper.symm ▸ hxfr
        exact h.2
  refine ⟨H, hH0, hH1, ?_, hcopy, hstrict, ?_, ?_⟩
  · rintro ⟨t, x⟩ hxR
    change Hfun (t, x) = D x
    exact if_neg hxR
  · rintro ⟨t, x⟩ hxfr
    by_cases hxR : (x : EuclideanSpace ℝ (Fin 2)) ∈ Rc.space
    · have hBd := (hstrict (t, x)).mpr hxfr
      change Hfun (t, x) ∈ BdM at hBd
      change B ∈ 𝓝[BdM] (Hfun (t, x))
      dsimp only [Hfun] at hBd ⊢
      rw [if_pos hxR] at hBd ⊢
      exact hbdbuf x.1 ⟨hxR, hxfr⟩ _ (hZdist t x hxR) hBd
    · change B ∈ 𝓝[BdM] (Hfun (t, x))
      dsimp only [Hfun]
      rw [if_neg hxR]
      exact hbuffer _ ⟨⟨x.1, hxfr⟩, rfl⟩
  · rintro ⟨t, x⟩
    change dist (Hfun (t, x)) (D x) < δ
    dsimp only [Hfun]
    by_cases hxR : (x : EuclideanSpace ℝ (Fin 2)) ∈ Rc.space
    · rw [if_pos hxR]
      exact hmetricbuf x.1 hxR _ (hZdist t x hxR)
    · rw [if_neg hxR, dist_self]
      exact hδ

/-- Concatenate actual homotopies while retaining a pointwise predicate
for every intermediate source map. -/
theorem exists_concat_with_pointwise_property
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g h : X → Y} (H J : C(unitInterval × X, Y))
    (hH0 : ∀ x, H (0, x) = f x) (hH1 : ∀ x, H (1, x) = g x)
    (hJ0 : ∀ x, J (0, x) = g x) (hJ1 : ∀ x, J (1, x) = h x)
    (P : (X → Y) → Prop)
    (hHP : ∀ t, P (fun x => H (t, x))) (hJP : ∀ t, P (fun x => J (t, x))) :
    ∃ K : C(unitInterval × X, Y),
      (∀ x, K (0, x) = f x) ∧ (∀ x, K (1, x) = h x) ∧
        ∀ t, P (fun x => K (t, x)) := by
  have hf : Continuous f := by
    have hc : Continuous (fun x => H (0, x)) :=
      H.continuous.comp (continuous_const.prodMk continuous_id)
    have heq : (fun x => H (0, x)) = f := funext hH0
    exact heq ▸ hc
  have hg : Continuous g := by
    have hc : Continuous (fun x => H (1, x)) :=
      H.continuous.comp (continuous_const.prodMk continuous_id)
    exact (funext hH1) ▸ hc
  have hh : Continuous h := by
    have hc : Continuous (fun x => J (1, x)) :=
      J.continuous.comp (continuous_const.prodMk continuous_id)
    exact (funext hJ1) ▸ hc
  let F : C(X, Y) := ⟨f, hf⟩
  let G : C(X, Y) := ⟨g, hg⟩
  let T : C(X, Y) := ⟨h, hh⟩
  let HH : ContinuousMap.HomotopyWith F G (fun c => P (⇑c)) :=
    { toHomotopy := { toContinuousMap := H, map_zero_left := hH0, map_one_left := hH1 }
      prop' := hHP }
  let JJ : ContinuousMap.HomotopyWith G T (fun c => P (⇑c)) :=
    { toHomotopy := { toContinuousMap := J, map_zero_left := hJ0, map_one_left := hJ1 }
      prop' := hJP }
  exact ⟨(HH.trans JJ).toContinuousMap, (HH.trans JJ).map_zero_left,
    (HH.trans JJ).map_one_left, (HH.trans JJ).prop'⟩

/-- Conditions on an intermediate map of the same actual source. -/
def SurfaceHomotopyConditions
    (P Z : Set (EuclideanSpace ℝ (Fin 2))) (C Bd B : Set M)
    (f : EuclideanSpace ℝ (Fin 2) → M) (δ : ℝ) (g : P → M) : Prop :=
  (∀ x : P, g x ∈ C) ∧
    (∀ x : P, g x ∈ Bd ↔ (x : EuclideanSpace ℝ (Fin 2)) ∈ frontier P) ∧
    (∀ x : P, (x : EuclideanSpace ℝ (Fin 2)) ∈ frontier P → B ∈ 𝓝[Bd] (g x)) ∧
    (∀ x : P, (x : EuclideanSpace ℝ (Fin 2)) ∈ Z → g x = f x) ∧
    ∀ x : P, dist (g x) (f x) ≤ δ

end RauzyN4.AnnularNormalization

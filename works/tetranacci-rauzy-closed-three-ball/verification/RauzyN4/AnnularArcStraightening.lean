import RauzyN4.AnnularBoundaryEndChart

/-!
Actual straightening along a selected boundary double arc of the
finite annular surface map.  Every endpoint and interior chart is
constructed from the old normal map and the actual ambient side;
the paid finite arc straightening then assembles the complete tube
coordinates.  The source is never replaced by a filled target disk.
-/

noncomputable section
open Set Topology Classical Metric
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularArcStraightening

open RauzyN4.AnnularNormalization RauzyN4.AnnularBoundaryEndChart

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

universe u

private theorem twoSided_at_of_proper
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : FiniteSurfaceMap M) {Bd : Set M}
    (hproper : D.domain ∩ (⇑D) ⁻¹' Bd = frontier D.domain) {y : M}
    (hnormal : ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
        (e '' (e.source ∩ Bd)) (e y))
    (hyBd : y ∉ Bd) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
      HasPLTwoSidedDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source) (e y) := by
  obtain ⟨e, he, hye, hcross⟩ := hnormal
  refine ⟨e, he, hye, ?_⟩
  rcases hcross with ⟨hmem, _⟩ | ⟨_, hdouble⟩
  · obtain ⟨z, ⟨hzsrc, hzBd⟩, hze⟩ := hmem
    exact (hyBd ((e.injOn hzsrc hye hze) ▸ hzBd)).elim
  · apply hdouble.hasPLTwoSidedDoubleCrossingAt (by simp)
    rintro x ⟨⟨hxdom, hxsrc⟩, hxy⟩
    have hxy' : e (D x) = e y := hxy
    have hxDy : D x = y := e.injOn hxsrc hye hxy'
    have hxint : x ∈ interior D.domain := by
      by_contra hxnot
      have hxfront : x ∈ frontier D.domain :=
        (mem_frontier_iff_notMem_interior hxdom).mpr hxnot
      exact hyBd (hxDy ▸ (hproper.symm.subset hxfront).2)
    have hdomnhds : D.domain ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxint
    have hcont : ContinuousAt D x := (D.continuousOn x hxdom).continuousAt hdomnhds
    have hpre : (⇑D) ⁻¹' e.source ∈ 𝓝 x := hcont (e.open_source.mem_nhds hxsrc)
    exact mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hdomnhds hpre)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_interior_straightening_chart (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {D : FiniteSurfaceMap L.space} {BdM : Set L.space},
      (D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain) →
      (∀ y ∈ doublePointSet (⇑D) D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      ∀ {y : L.space}, y ∈ doublePointSet D D.domain → y ∉ BdM →
        ∀ {O : Set L.space}, IsOpen O → y ∈ O →
          ∃ (ψ : (ℝ × ℝ) × ℝ → E) (V : Set ((ℝ × ℝ) × ℝ)) (Ω : Set E),
            IsOpen V ∧ IsOpen Ω ∧ IsPLHomeomorphOn ψ V (L.space ∩ Ω) ∧ (y : E) ∈ Ω ∧
              (∀ p ∈ V, ψ p ∈ Subtype.val '' (D '' D.domain) ↔ p ∈ crossPlanes) ∧
              (∀ p ∈ V, ψ p ∈ Subtype.val '' doublePointSet D D.domain ↔ p.1 = 0) ∧
              ∀ p ∈ V, ψ p ∈ Subtype.val '' O := by
  let _ := combinatorialChartedSpace L hL
  have _ : HasGroupoid L.space (plGroupoid 3) := combinatorialChartedSpace_hasGroupoid L hL
  intro D BdM hproper hnormal y hy hyBd O hO hyO
  obtain ⟨e, he, hye, hcross⟩ := twoSided_at_of_proper D hproper (hnormal y hy) hyBd
  have hemax : e ∈ (plGroupoid 3).maximalAtlas L.space :=
    StructureGroupoid.subset_maximalAtlas _ he
  obtain ⟨a, b, A, B', haA, hbB, hfa, hfb, hAP, hBP, hdisj, hAn, hBn, hfA, hfB, htwo,
    hfiber⟩ := hcross
  obtain ⟨U, V₁, h, Lq, hU, hV₁, heyU, hh, hh0, hnear⟩ := htwo.exists_linearEquiv_normalForm
  have hOnhds : e.symm ⁻¹' O ∈ 𝓝 (e y) :=
    (e.continuousAt_symm (e.map_source hye)).preimage_mem_nhds
      (by rw [e.left_inv hye]; exact hO.mem_nhds hyO)
  have hev : ∀ᶠ z in 𝓝 (e y),
      ((z ∈ (e ∘ D) '' A ↔ (Lq (h z)).2.2 = 0) ∧ (z ∈ (e ∘ D) '' B' ↔ (Lq (h z)).2.1 = 0)) ∧
        (D.domain ∩ D ⁻¹' e.source) ∩ (e ∘ D) ⁻¹' {z} ⊆ A ∪ B' ∧ z ∈ U ∧ z ∈ e.target ∧
          e.symm z ∈ O := by
    filter_upwards [hnear, hfiber, hU.mem_nhds heyU, e.open_target.mem_nhds (e.map_source hye),
      hOnhds] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨U₀, hU₀sub, hU₀o, heyU₀⟩ := _root_.mem_nhds_iff.mp hev
  have hU₀U : U₀ ⊆ U := fun z hz => (hU₀sub hz).2.2.1
  have hU₀t : U₀ ⊆ e.target := fun z hz => (hU₀sub hz).2.2.2.1
  have hhU₀o : IsOpen (h '' U₀) := hh.isOpen_image_of_isOpen hV₁ hU₀o hU₀U
  have hhU₀ : IsPLHomeomorphOn h U₀ (h '' U₀) := hh.restrict_isOpen hU₀o hU₀U hhU₀o
  obtain ⟨hLo, hLq⟩ := isPLHomeomorphOn_linearEquiv_image Lq hhU₀o
  obtain ⟨hσo, hσ⟩ := isPLHomeomorphOn_linearEquiv_image crossNormalFormEquiv hLo
  set V := (fun x => crossNormalFormEquiv x) '' ((fun x => Lq x) '' (h '' U₀)) with hVdef
  set k : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ := fun z => crossNormalFormEquiv (Lq (h z))
    with hkdef
  have hk : IsPLHomeomorphOn k U₀ V := (hhU₀.trans hLq).trans hσ
  obtain ⟨Ω, hΩ, hΩeq, hvalPL⟩ :=
    exists_isPLHomeomorphOn_val_symm_of_mem_maximalAtlas (E := E) L hL hemax hU₀o hU₀t
  set ψ : (ℝ × ℝ) × ℝ → E :=
    (fun x => ((e.symm x : L.space) : E)) ∘ Function.invFunOn k U₀ with hψdef
  have hψ : IsPLHomeomorphOn ψ V (L.space ∩ Ω) := hk.symm.trans hvalPL
  have hyΩ : (y : E) ∈ Ω := by
    have h1 : y ∈ Subtype.val ⁻¹' Ω := by
      rw [hΩeq]
      exact ⟨e y, heyU₀, e.left_inv hye⟩
    exact h1
  have hZz : ∀ z ∈ U₀, e.symm z ∈ D '' D.domain ↔ z ∈ (e ∘ D) '' A ∨ z ∈ (e ∘ D) '' B' := by
    intro z hz
    have hzt := hU₀t hz
    constructor
    · rintro ⟨x, hx, hxz⟩
      have hxP : x ∈ D.domain ∩ D ⁻¹' e.source := ⟨hx, by
        change D x ∈ e.source
        rw [hxz]
        exact e.map_target hzt⟩
      have hfx : (e ∘ D) x = z := by
        change e (D x) = z
        rw [hxz, e.right_inv hzt]
      rcases (hU₀sub hz).2.1 ⟨hxP, hfx⟩ with hxA | hxB
      · exact Or.inl ⟨x, hxA, hfx⟩
      · exact Or.inr ⟨x, hxB, hfx⟩
    · rintro (⟨x, hx, hxz⟩ | ⟨x, hx, hxz⟩)
      · have hxP := hAP hx
        refine ⟨x, hxP.1, ?_⟩
        rw [← hxz]
        exact (e.left_inv hxP.2).symm
      · have hxP := hBP hx
        refine ⟨x, hxP.1, ?_⟩
        rw [← hxz]
        exact (e.left_inv hxP.2).symm
  have hDz : ∀ z ∈ U₀, e.symm z ∈ doublePointSet D D.domain ↔
      z ∈ (e ∘ D) '' A ∧ z ∈ (e ∘ D) '' B' := by
    intro z hz
    have hzt := hU₀t hz
    rw [← mem_inter_iff, ← mem_doublePointSet_iff_mem_image_inter_of_injOn (e ∘ D) hAP hBP hdisj
      hfA.bijOn.injOn hfB.bijOn.injOn (hU₀sub hz).2.1,
      doublePointSet_comp_openPartialHomeomorph D D.domain e]
    constructor
    · intro h1
      exact ⟨e.symm z, ⟨h1, e.map_target hzt⟩, e.right_inv hzt⟩
    · rintro ⟨w, ⟨hw, hwe⟩, hwz⟩
      rw [← hwz, e.left_inv hwe]
      exact hw
  have hpt : ∀ p ∈ V, Function.invFunOn k U₀ p ∈ U₀ ∧ k (Function.invFunOn k U₀ p) = p :=
    fun p hp => ⟨hk.bijOn.surjOn.mapsTo_invFunOn hp, hk.bijOn.invOn_invFunOn.2 hp⟩
  refine ⟨ψ, V, Ω, hσo, hΩ, hψ, hyΩ, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨hz, hkz⟩ := hpt p hp
    set z := Function.invFunOn k U₀ p
    have hsh := (hU₀sub hz).1
    change ((e.symm z : L.space) : E) ∈ Subtype.val '' (D '' D.domain) ↔ p ∈ crossPlanes
    rw [Subtype.val_injective.mem_set_image, hZz z hz, hsh.1, hsh.2, ← hkz]
    change _ ↔ (Lq (h z)).2.1 = 0 ∨ (Lq (h z)).2.2 = 0
    exact or_comm
  · obtain ⟨hz, hkz⟩ := hpt p hp
    set z := Function.invFunOn k U₀ p
    have hsh := (hU₀sub hz).1
    change ((e.symm z : L.space) : E) ∈ Subtype.val '' doublePointSet D D.domain ↔ p.1 = 0
    rw [Subtype.val_injective.mem_set_image, hDz z hz, hsh.1, hsh.2, ← hkz]
    change _ ↔ ((Lq (h z)).2.1, (Lq (h z)).2.2) = ((0 : ℝ), (0 : ℝ))
    rw [Prod.mk.injEq]
    exact and_comm
  · obtain ⟨hz, -⟩ := hpt p hp
    exact ⟨_, (hU₀sub hz).2.2.2.2, rfl⟩


/-! The entire selected arc, including both actual boundary endpoints. -/

theorem exists_arc_straightening (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (BdM W Γ : Set L.space),
      (D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain) →
      (∀ y ∈ doublePointSet (⇑D) D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      BoundarySideOn D W BdM → Γ ⊆ doublePointSet D D.domain →
      ∀ (γ : ℝ → L.space), ContinuousOn γ (Icc 0 1) → InjOn γ (Icc 0 1) →
        γ '' Icc 0 1 = Γ → γ 0 ∈ BdM → γ 1 ∈ BdM →
        (∀ r ∈ Ioo (0 : ℝ) 1, γ r ∉ BdM) →
        ∃ (Φ : (ℝ × ℝ) × ℝ → E) (N : Set ((ℝ × ℝ) × ℝ)) (Ω : Set E) (τ : ℝ),
          IsOpen N ∧ IsOpen Ω ∧ IsPLHomeomorphOn Φ N (L.space ∩ Ω) ∧ 0 < τ ∧
            coreSegment τ ⊆ N ∧ Φ '' coreSegment τ = Subtype.val '' Γ ∧
            (∀ p ∈ N, Φ p ∈ Subtype.val '' (D '' D.domain) ↔
              p ∈ crossPlanes ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
            (∀ p ∈ N, Φ p ∈ Subtype.val '' doublePointSet D D.domain ↔
              p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
            (∀ p ∈ N, Φ p ∈ Subtype.val '' W ↔ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
            (∀ p ∈ N, Φ p ∈ Subtype.val '' BdM ↔ p.2 = 0 ∨ p.2 = τ) := by
  let _ := combinatorialChartedSpace L hL
  intro D BdM W Γ hproper hnormal hside hΓ γ hγc hγi hγimg hγ0 hγ1 hγint
  have hγAc : ContinuousOn (fun r => (γ r : E)) (Icc 0 1) :=
    continuous_subtype_val.comp_continuousOn hγc
  have hγAi : InjOn (fun r => (γ r : E)) (Icc 0 1) := fun r hr s hs h =>
    hγi hr hs (Subtype.ext h)
  have hγDP : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ doublePointSet D D.domain := fun r hr =>
    hΓ (hγimg ▸ mem_image_of_mem γ hr)
  obtain ⟨ψ₀, V₀, Ω₀, hV₀, hΩ₀, hψ₀, h0V₀, hψ₀0, hψ₀Z, hψ₀D, hψ₀W, hψ₀Bd⟩ :=
    exists_end_chart L hL D BdM W hproper hnormal hside (γ 0)
      (hγDP 0 ⟨le_rfl, zero_le_one⟩) hγ0
  obtain ⟨ψ, V, Ω₁, hV, hΩ₁, hψ, h0V, hψ0, hψZ, hψD, hψW, hψBd⟩ :=
    exists_end_chart L hL D BdM W hproper hnormal hside (γ 1)
      (hγDP 1 ⟨zero_le_one, le_rfl⟩) hγ1
  have hcont : Continuous axisFlip := continuous_fst.prodMk continuous_snd.neg
  have hψ₁ : IsPLHomeomorphOn (ψ ∘ axisFlip) (axisFlip ⁻¹' V) (L.space ∩ Ω₁) :=
    (isPLHomeomorphOn_axisFlip hV).trans hψ
  have hγ1Ω₁ : (γ 1 : E) ∈ Ω₁ := by
    have h := hψ.bijOn.mapsTo h0V
    rw [hψ0] at h
    exact h.2
  have hint : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ (ψ' : (ℝ × ℝ) × ℝ → E)
      (V' : Set ((ℝ × ℝ) × ℝ)) (Ω' : Set E), IsOpen V' ∧ IsOpen Ω' ∧
        IsPLHomeomorphOn ψ' V' (L.space ∩ Ω') ∧ (γ r : E) ∈ Ω' ∧
        (∀ p ∈ V', ψ' p ∈ Subtype.val '' (D '' D.domain) ↔ p ∈ crossPlanes) ∧
        (∀ p ∈ V', ψ' p ∈ Subtype.val '' doublePointSet D D.domain ↔ p.1 = 0) ∧
        (∀ p ∈ V', ψ' p ∈ Subtype.val '' W) ∧ ∀ p ∈ V', ψ' p ∉ Subtype.val '' BdM := by
    intro r hr
    have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
    have hyBd := hγint r hr
    have hO : IsOpen (interior W ∩ BdMᶜ) :=
      isOpen_interior.inter hside.2.2.1.isOpen_compl
    have hyO : γ r ∈ interior W ∩ BdMᶜ := by
      refine ⟨?_, hyBd⟩
      obtain ⟨x, hx, -, -, -, hxy, -⟩ := hγDP r hrI
      apply hside.2.2.2.1
      refine ⟨x, ⟨hx, fun hxf => hyBd ?_⟩, hxy⟩
      have hxf' : D x ∈ BdM := (hproper.symm.subset hxf).2
      exact hxy ▸ hxf'
    obtain ⟨ψ', V', Ω', hV', hΩ', hψ', hyΩ', hZ', hD', hO'⟩ :=
      exists_interior_straightening_chart L hL hproper hnormal (hγDP r hrI) hyBd hO hyO
    refine ⟨ψ', V', Ω', hV', hΩ', hψ', hyΩ', hZ', hD', fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨w, hw, hwp⟩ := hO' p hp
      exact ⟨w, interior_subset hw.1, hwp⟩
    · rintro ⟨w, hw, hwp⟩
      obtain ⟨w', hw', hw'p⟩ := hO' p hp
      have hww : w = w' := Subtype.ext (hwp.trans hw'p.symm)
      exact hw'.2 (hww ▸ hw)
  obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, hZ, hDP, hW, hBd⟩ :=
    exists_arcStraightening (S := L.space) (Z := Subtype.val '' (D '' D.domain))
      (D := Subtype.val '' doublePointSet D D.domain) (W := Subtype.val '' W)
      (Bd := Subtype.val '' BdM) hγAc hγAi (fun r _ => (γ r).2)
      (fun r hr => ⟨γ r, hγDP r hr, rfl⟩) ⟨γ 1, hγ1, rfl⟩ hV₀ hΩ₀ hψ₀ h0V₀ hψ₀0 hψ₀Z hψ₀D
      hψ₀W hψ₀Bd (hV.preimage hcont) hΩ₁ hψ₁ hγ1Ω₁
      (fun p hp => by
        rw [Function.comp_apply, hψZ _ hp]
        exact and_congr Iff.rfl neg_nonneg)
      (fun p hp => by
        rw [Function.comp_apply, hψD _ hp]
        exact and_congr Iff.rfl neg_nonneg)
      (fun p hp => by
        rw [Function.comp_apply, hψW _ hp]
        exact neg_nonneg)
      (fun p hp => by
        rw [Function.comp_apply, hψBd _ hp]
        exact neg_eq_zero)
      hint
  refine ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, ?_, hZ, hDP, hW, hBd⟩
  rw [hcoreimg, ← hγimg, image_image]

end RauzyN4.AnnularArcStraightening


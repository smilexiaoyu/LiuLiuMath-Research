import RauzyN4.AnnularArcStraightening

/-!
A real narrow PL tube around the selected old boundary branch.
Its end disks remain in the supplied actual common-wall buffer,
and the complete tube may be kept away from a closed protected image.
The tube, its scale and all its standard coordinates are constructed.
-/

noncomputable section
open Set Topology Classical Metric
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularBoundaryArcTube

open RauzyN4.AnnularNormalization RauzyN4.AnnularBoundaryEndChart
open RauzyN4.AnnularArcStraightening

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_tube_of_straightening (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {Z Δ Γ BdM B W : Set L.space}, Γ ⊆ Δ →
      ∀ {Φ : (ℝ × ℝ) × ℝ → E} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set E} {τ : ℝ},
        IsOpen N → IsOpen Ω → IsPLHomeomorphOn Φ N (L.space ∩ Ω) → 0 < τ →
        coreSegment τ ⊆ N → Φ '' coreSegment τ = Subtype.val '' Γ →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' Z ↔
          p ∈ crossPlanes ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' Δ ↔
          p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' W ↔ 0 ≤ p.2 ∧ p.2 ≤ τ) →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' BdM ↔ p.2 = 0 ∨ p.2 = τ) →
        (∀ z ∈ Γ ∩ BdM, B ∈ 𝓝[BdM] z) →
        ∃ (chart : (ℝ × ℝ) × ℝ → L.space),
          CrossSeamTubeCore chart Z Δ Γ (Subtype.val ⁻¹' Ω) ∧
          Nonempty (PLSeamTubeChart L.space chart) ∧
          IsPiecewiseAffineOn (Subtype.val ∘ chart : (ℝ × ℝ) × ℝ → E) spliceCylinder ∧
          chart '' spliceCylinder ⊆ W ∧
          chart '' spliceCylinder ∩ BdM = chart '' spliceEndDisks ∧
          ∀ z ∈ chart '' spliceEndDisks, B ∈ 𝓝[BdM] z := by
  let _ := combinatorialChartedSpace L hL
  intro Z Δ Γ BdM B W hΓ Φ N Ω τ hN hΩ hΦ hτ hcore hcoreimg hZ hDP hW hBd hbuf
  have hΦS : ∀ p ∈ N, Φ p ∈ L.space := fun p hp => (hΦ.bijOn.mapsTo hp).1
  have hΦcont : ContinuousOn Φ N := hΦ.isPiecewiseAffineOn.continuousOn
  have hend : ∀ q ∈ coreSegment τ, q.2 = 0 ∨ q.2 = τ → ∃ δ > 0, ∃ u : Set L.space,
      IsOpen u ∧ u ∩ BdM ⊆ B ∧ ∀ p ∈ ball q δ, p ∈ N ∧ Φ p ∈ Subtype.val '' u := by
    intro q hq hq2
    have hqN := hcore hq
    set m : L.space := ⟨Φ q, hΦS q hqN⟩ with hmdef
    have hmBd : m ∈ BdM := by
      obtain ⟨w, hw, hwq⟩ := (hBd q hqN).mpr hq2
      rwa [show m = w from Subtype.ext hwq.symm]
    have hmΓ : m ∈ Γ := by
      have hm : (m : E) ∈ Subtype.val '' Γ := by
        rw [← hcoreimg]
        exact ⟨q, hq, rfl⟩
      exact Subtype.val_injective.mem_set_image.mp hm
    obtain ⟨u, hu, hmu, huB⟩ := mem_nhdsWithin.mp (hbuf m ⟨hmΓ, hmBd⟩)
    obtain ⟨Ωu, hΩu, hΩueq⟩ := isOpen_induced_iff.mp hu
    have hq' : Φ q ∈ Ωu := by
      have : m ∈ Subtype.val ⁻¹' Ωu := by rw [hΩueq]; exact hmu
      exact this
    have hpre : N ∩ Φ ⁻¹' Ωu ∈ 𝓝 q :=
      Filter.inter_mem (hN.mem_nhds hqN) ((hΦcont.continuousAt (hN.mem_nhds hqN)).preimage_mem_nhds
        (hΩu.mem_nhds hq'))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨δ, hδ, u, hu, huB, fun p hp => ⟨(hball hp).1, ?_⟩⟩
    refine ⟨⟨Φ p, hΦS p (hball hp).1⟩, ?_, rfl⟩
    have : (⟨Φ p, hΦS p (hball hp).1⟩ : L.space) ∈ Subtype.val ⁻¹' Ωu := (hball hp).2
    rwa [hΩueq] at this
  obtain ⟨δ₀, hδ₀, u₀, hu₀, hu₀B, hball₀⟩ :=
    hend ((0, 0), 0) ⟨rfl, le_rfl, hτ.le⟩ (Or.inl rfl)
  obtain ⟨δ₁, hδ₁, u₁, hu₁, hu₁B, hball₁⟩ :=
    hend ((0, 0), τ) ⟨rfl, hτ.le, le_rfl⟩ (Or.inr rfl)
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_coreSegment τ).exists_thickening_subset_open hN hcore
  set ε := min δ (min δ₀ δ₁) / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεδ : ε < δ := by
    have := min_le_left δ (min δ₀ δ₁)
    rw [hεdef]
    linarith
  have hεδ₀ : ε < δ₀ := by
    have := (min_le_right δ (min δ₀ δ₁)).trans (min_le_left δ₀ δ₁)
    rw [hεdef]
    linarith
  have hεδ₁ : ε < δ₁ := by
    have := (min_le_right δ (min δ₀ δ₁)).trans (min_le_right δ₀ δ₁)
    rw [hεdef]
    linarith
  set sc : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) × ℝ :=
    (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) ε hε.ne').prodCongr
      (LinearEquiv.smulOfNeZero ℝ ℝ τ hτ.ne') with hscdef
  have hscapp : ∀ p : (ℝ × ℝ) × ℝ, sc p = (ε • p.1, τ * p.2) := fun p => by
    rw [hscdef, LinearEquiv.prodCongr_apply, LinearEquiv.smulOfNeZero_apply,
      LinearEquiv.smulOfNeZero_apply, smul_eq_mul]
  have hsccont : Continuous (fun p => sc p) := sc.toContinuousLinearEquiv.continuous
  set N' := (fun p => sc p) ⁻¹' N with hN'def
  have hN' : IsOpen N' := hN.preimage hsccont
  have hscN : (fun p => sc p) '' N' = N := image_preimage_eq N sc.surjective
  have hg : IsPLHomeomorphOn (Φ ∘ fun p => sc p) N' (L.space ∩ Ω) := by
    have h := (isPLHomeomorphOn_linearEquiv_image sc hN').2
    rw [hscN] at h
    exact h.trans hΦ
  have hdist : ∀ p ∈ spliceCylinder, sc p ∈ ball (((0 : ℝ), (0 : ℝ)), τ * p.2) δ ∧
      ‖(sc p).1‖ ≤ ε := by
    intro p hp
    have hn := norm_fst_le_one_of_mem_spliceCylinder hp
    have h1 : ‖(sc p).1‖ ≤ ε := by
      rw [hscapp, norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith [norm_nonneg p.1]
    refine ⟨?_, h1⟩
    rw [mem_ball, Prod.dist_eq, hscapp]
    apply max_lt
    · rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
      rw [hscapp] at h1
      linarith
    · rw [dist_self]
      exact hδ
  have hcyl : ∀ p ∈ spliceCylinder, sc p ∈ N ∧ 0 ≤ (sc p).2 ∧ (sc p).2 ≤ τ := by
    intro p hp
    have h2 : 0 ≤ p.2 ∧ p.2 ≤ 1 := hp.2
    have hcoreq : (((0 : ℝ), (0 : ℝ)), τ * p.2) ∈ coreSegment τ :=
      ⟨rfl, mul_nonneg hτ.le h2.1, by nlinarith⟩
    refine ⟨hthick (mem_thickening_iff.mpr ⟨_, hcoreq, (hdist p hp).1⟩), ?_, ?_⟩
    · rw [hscapp]
      exact mul_nonneg hτ.le h2.1
    · rw [hscapp]
      nlinarith
  have hcylN' : spliceCylinder ⊆ N' := fun p hp => (hcyl p hp).1
  set m₀ : L.space := ⟨Φ ((0, 0), 0), hΦS _ (hcore ⟨rfl, le_rfl, hτ.le⟩)⟩
  set chart : (ℝ × ℝ) × ℝ → L.space := fun p =>
    if h : Φ (sc p) ∈ L.space then ⟨Φ (sc p), h⟩ else m₀ with hchartdef
  have hchart : ∀ p ∈ spliceCylinder, (chart p : E) = Φ (sc p) := fun p hp => by
    simp only [hchartdef, dif_pos (hΦS _ (hcyl p hp).1)]
  have hX : ∀ p ∈ spliceCylinder, sc p ∈ crossPlanes ↔ p ∈ crossingFigure := by
    intro p hp
    change (ε * p.1.1 = 0 ∨ ε * p.1.2 = 0) ↔ _
    simp only [crossingFigure, crossingArcX, crossingArcY, mem_prod, mem_union, mem_sep_iff,
      mul_eq_zero, hε.ne', false_or]
    exact ⟨fun h => ⟨h.imp (fun h' => ⟨hp.1, h'⟩) fun h' => ⟨hp.1, h'⟩, hp.2⟩,
      fun h => h.1.imp (fun h' => h'.2) fun h' => h'.2⟩
  have hcoreiff : ∀ p ∈ spliceCylinder, (sc p).1 = 0 ↔ p ∈ spliceCore := by
    intro p hp
    rw [hscapp]
    change ε • p.1 = 0 ↔ p.1 ∈ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) ∧ p.2 ∈ Icc 0 1
    rw [smul_eq_zero, or_iff_right hε.ne', mem_singleton_iff, Prod.mk_zero_zero]
    exact ⟨fun h => ⟨h, hp.2⟩, fun h => h.1⟩
  have hendiff : ∀ p ∈ spliceCylinder, ((sc p).2 = 0 ∨ (sc p).2 = τ) ↔ p ∈ spliceEndDisks := by
    intro p hp
    rw [hscapp]
    change (τ * p.2 = 0 ∨ τ * p.2 = τ) ↔ p.1 ∈ spliceSquare ∧ p.2 ∈ ({0, 1} : Set ℝ)
    rw [mem_insert_iff, mem_singleton_iff, mul_eq_zero, or_iff_right hτ.ne']
    have h1 : τ * p.2 = τ ↔ p.2 = 1 := by
      constructor
      · intro h
        have := mul_left_cancel₀ hτ.ne' (h.trans (mul_one τ).symm)
        exact this
      · intro h
        rw [h, mul_one]
    rw [h1]
    exact ⟨fun h => ⟨hp.1, h⟩, fun h => h.2⟩
  have hinjchart : InjOn chart spliceCylinder := fun p hp q hq hpq =>
    hg.bijOn.injOn (hcylN' hp) (hcylN' hq) (by
      change Φ (sc p) = Φ (sc q)
      rw [← hchart p hp, ← hchart q hq, hpq])
  have hvalimg : ∀ S ⊆ spliceCylinder, Subtype.val '' (chart '' S) = Φ '' ((fun p => sc p) '' S) :=
    fun S hS => by
      rw [image_image, image_image]
      exact image_congr fun p hp => hchart p (hS hp)
  have hcoreS : spliceCore ⊆ spliceCylinder := spliceCore_subset_spliceCylinder
  have hscCore : (fun p => sc p) '' spliceCore = coreSegment τ := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpc := hcoreS hp
      exact ⟨(hcoreiff p hpc).mpr hp, (hcyl p hpc).2.1, (hcyl p hpc).2.2⟩
    · rintro ⟨hq1, hq2, hq3⟩
      refine ⟨((0, 0), q.2 / τ), ⟨rfl, div_nonneg hq2 hτ.le, (div_le_one hτ).mpr hq3⟩, ?_⟩
      change sc ((0, 0), q.2 / τ) = q
      rw [hscapp]
      refine Prod.ext ?_ ?_
      · change ε • ((0 : ℝ), (0 : ℝ)) = q.1
        rw [hq1, Prod.mk_zero_zero, smul_zero]
      · change τ * (q.2 / τ) = q.2
        field_simp
  refine ⟨chart, ⟨continuous_subtype_val.isOpen_preimage Ω hΩ, ?_,
    hinjchart, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact ((hΦcont.comp hsccont.continuousOn fun p hp => hp).mono hcylN').congr
      fun p hp => hchart p hp
  · rintro _ ⟨p, hp, rfl⟩
    change (chart p : E) ∈ Ω
    rw [hchart p hp]
    exact (hΦ.bijOn.mapsTo (hcyl p hp).1).2
  · apply Subtype.val_injective.image_injective
    change Subtype.val '' (chart '' spliceCore) = _
    rw [hvalimg _ hcoreS, hscCore, hcoreimg]
  · apply Subtype.val_injective.image_injective
    change Subtype.val '' (chart '' crossingFigure) =
      Subtype.val '' (Z ∩ chart '' spliceCylinder)
    rw [hvalimg _ crossingFigure_subset_spliceCylinder,
      image_inter Subtype.val_injective, hvalimg _ subset_rfl]
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hpc := crossingFigure_subset_spliceCylinder hp
      refine ⟨(hZ _ (hcyl p hpc).1).mpr ⟨(hX p hpc).mpr hp, (hcyl p hpc).2⟩, _,
        ⟨p, hpc, rfl⟩, rfl⟩
    · rintro ⟨hyZ, _, ⟨p, hpc, rfl⟩, rfl⟩
      have h := ((hZ _ (hcyl p hpc).1).mp hyZ).1
      exact ⟨_, ⟨p, (hX p hpc).mp h, rfl⟩, rfl⟩
  · ext z
    constructor
    · rintro ⟨hzD, hzΩ⟩
      have hzmem : (z : E) ∈ L.space ∩ Ω := ⟨z.2, hzΩ⟩
      obtain ⟨p, hpN, hpz⟩ := hΦ.bijOn.surjOn hzmem
      have hpD : Φ p ∈ Subtype.val '' Δ := ⟨z, hzD, hpz.symm⟩
      have hpcore := (hDP p hpN).mp hpD
      have hmem : Φ p ∈ Φ '' coreSegment τ := ⟨p, hpcore, rfl⟩
      rw [hcoreimg, hpz] at hmem
      exact (Subtype.val_injective.mem_set_image).mp hmem
    · intro hz
      refine ⟨hΓ hz, ?_⟩
      have hmem : (z : E) ∈ Φ '' coreSegment τ := by
        rw [hcoreimg]
        exact ⟨z, hz, rfl⟩
      obtain ⟨p, hp, hpz⟩ := hmem
      change (z : E) ∈ Ω
      rw [← hpz]
      exact (hΦ.bijOn.mapsTo (hcore hp)).2
  · exact nonempty_plSeamTubeChart_of_isPLHomeomorphOn L hL hN' hΩ hg hcylN' hchart
  · exact (hg.isPiecewiseAffineOn.mono_of_isPolyhedron
      isPLBall_spliceCylinder.isPolyhedron hcylN').congr (fun p hp => hchart p hp)
  · rintro _ ⟨p, hp, rfl⟩
    have h := (hW _ (hcyl p hp).1).mpr (hcyl p hp).2
    rw [← hchart p hp] at h
    exact (Subtype.val_injective.mem_set_image).mp h
  · ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hzB⟩
      have h : Φ (sc p) ∈ Subtype.val '' BdM := by
        rw [← hchart p hp]
        exact ⟨_, hzB, rfl⟩
      exact ⟨p, (hendiff p hp).mp ((hBd _ (hcyl p hp).1).mp h), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hpc := spliceEndDisks_subset_spliceCylinder hp
      refine ⟨⟨p, hpc, rfl⟩, ?_⟩
      have h := (hBd _ (hcyl p hpc).1).mpr ((hendiff p hpc).mpr hp)
      rw [← hchart p hpc] at h
      exact (Subtype.val_injective.mem_set_image).mp h
  · rintro _ ⟨p, hp, rfl⟩
    have hpc := spliceEndDisks_subset_spliceCylinder hp
    have hp2 : p.2 = 0 ∨ p.2 = 1 := by
      rcases hp.2 with h | h
      · exact Or.inl h
      · exact Or.inr (mem_singleton_iff.mp h)
    have hn := (hdist p hpc).2
    rcases hp2 with h0 | h1
    · have hb : sc p ∈ ball (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) δ₀ := by
        rw [mem_ball, Prod.dist_eq]
        apply max_lt
        · rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
          linarith
        · rw [hscapp, h0, mul_zero, dist_self]
          exact hδ₀
      obtain ⟨-, w, hw, hwp⟩ := hball₀ _ hb
      have hcw : chart p = w := Subtype.ext ((hchart p hpc).trans hwp.symm)
      change B ∈ 𝓝[BdM] chart p
      rw [hcw]
      exact mem_nhdsWithin.mpr ⟨u₀, hu₀, hw, hu₀B⟩
    · have hb : sc p ∈ ball (((0 : ℝ), (0 : ℝ)), τ) δ₁ := by
        rw [mem_ball, Prod.dist_eq]
        apply max_lt
        · rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
          linarith
        · rw [hscapp, h1, mul_one, dist_self]
          exact hδ₁
      obtain ⟨-, w, hw, hwp⟩ := hball₁ _ hb
      have hcw : chart p = w := Subtype.ext ((hchart p hpc).trans hwp.symm)
      change B ∈ 𝓝[BdM] chart p
      rw [hcw]
      exact mem_nhdsWithin.mpr ⟨u₁, hu₁, hw, hu₁B⟩

/-! Shrink the actual straightening before choosing its uniform width. -/

theorem exists_tube_of_straightening_avoiding (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {Z Δ Γ BdM B W F : Set L.space}, Γ ⊆ Δ → IsClosed F → Disjoint Γ F →
      ∀ {Φ : (ℝ × ℝ) × ℝ → E} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set E} {τ : ℝ},
        IsOpen N → IsOpen Ω → IsPLHomeomorphOn Φ N (L.space ∩ Ω) → 0 < τ →
        coreSegment τ ⊆ N → Φ '' coreSegment τ = Subtype.val '' Γ →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' Z ↔
          p ∈ crossPlanes ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' Δ ↔
          p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' W ↔ 0 ≤ p.2 ∧ p.2 ≤ τ) →
        (∀ p ∈ N, Φ p ∈ Subtype.val '' BdM ↔ p.2 = 0 ∨ p.2 = τ) →
        (∀ z ∈ Γ ∩ BdM, B ∈ 𝓝[BdM] z) →
        ∃ (U : Set L.space) (chart : (ℝ × ℝ) × ℝ → L.space),
          CrossSeamTubeCore chart Z Δ Γ U ∧
          Nonempty (PLSeamTubeChart L.space chart) ∧
          IsPiecewiseAffineOn (Subtype.val ∘ chart : (ℝ × ℝ) × ℝ → E) spliceCylinder ∧
          chart '' spliceCylinder ⊆ W ∧
          chart '' spliceCylinder ∩ BdM = chart '' spliceEndDisks ∧
          (∀ z ∈ chart '' spliceEndDisks, B ∈ 𝓝[BdM] z) ∧
          chart '' spliceEndDisks ⊆ B ∧ Disjoint U F := by
  let _ := combinatorialChartedSpace L hL
  intro Z Δ Γ BdM B W F hΓ hF hΓF Φ N Ω τ hN hΩ hΦ hτ hcore hcoreimg hZ hDP hW hBd hbuf
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp hF.isOpen_compl
  have hN' : IsOpen (N ∩ Φ ⁻¹' O) :=
    hΦ.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage hN hO
  have hΦ' : IsPLHomeomorphOn Φ (N ∩ Φ ⁻¹' O) (L.space ∩ (Ω ∩ O)) := by
    simpa only [inter_assoc] using hΦ.restrict_preimage_isOpen hN hO
  have hcore' : coreSegment τ ⊆ N ∩ Φ ⁻¹' O := by
    intro p hp
    refine ⟨hcore hp, ?_⟩
    obtain ⟨z, hzΓ, hzp⟩ := hcoreimg.subset ⟨p, hp, rfl⟩
    have hzO : z ∈ Subtype.val ⁻¹' O := by
      rw [hOeq]
      exact fun hzF => Set.disjoint_left.mp hΓF hzΓ hzF
    change Φ p ∈ O
    rw [← hzp]
    exact hzO
  obtain ⟨chart, hchart, hPL, hPA, hside, hend, hbuf'⟩ :=
    exists_tube_of_straightening L hL hΓ hN' (hΩ.inter hO) hΦ' hτ hcore' hcoreimg
      (fun p hp => hZ p hp.1) (fun p hp => hDP p hp.1)
      (fun p hp => hW p hp.1) (fun p hp => hBd p hp.1) hbuf
  refine ⟨Subtype.val ⁻¹' (Ω ∩ O), chart, hchart, hPL, hPA, hside, hend, hbuf', ?_, ?_⟩
  · intro z hz
    have hzBd : z ∈ BdM := (hend.symm.subset hz).2
    exact mem_of_mem_nhdsWithin hzBd (hbuf' z hz)
  · apply Set.disjoint_left.mpr
    intro z hz hzF
    have hzO : z ∈ Subtype.val ⁻¹' O := hz.2
    rw [hOeq] at hzO
    exact hzO hzF

/-- The protected source image cannot meet any old double branch. -/
theorem disjoint_doublePointSet_image_of_clean {X M : Type*}
    (f : X → M) {P K : Set X}
    (hclean : ∀ x ∈ K, ∀ y ∈ P, f y = f x → y = x) :
    Disjoint (doublePointSet f P) (f '' K) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨a, ha, b, hb, hab, haz, hbz⟩ ⟨x, hx, hxz⟩
  have hax := hclean x hx a ha (haz.trans hxz.symm)
  have hbx := hclean x hx b hb (hbz.trans hxz.symm)
  exact hab (hax.trans hbx.symm)

/-- Whole actual branch consumer: no endpoint chart, straightening, tube or
repaired-map property is supplied by the caller. -/
theorem exists_boundary_arc_tube (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (BdM B W Γ : Set L.space),
      (D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain) →
      (∀ y ∈ doublePointSet (⇑D) D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
            (e '' (e.source ∩ BdM)) (e y)) →
      BoundarySideOn D W BdM → Γ ⊆ doublePointSet D D.domain →
      (∀ z ∈ D '' frontier D.domain, B ∈ 𝓝[BdM] z) →
      ∀ (K : Set (EuclideanSpace ℝ (Fin 2))), IsCompact K → K ⊆ D.domain →
        (∀ x ∈ K, ∀ y ∈ D.domain, D y = D x → y = x) →
      ∀ (γ : ℝ → L.space), ContinuousOn γ (Icc 0 1) → InjOn γ (Icc 0 1) →
        γ '' Icc 0 1 = Γ → γ 0 ∈ BdM → γ 1 ∈ BdM →
        (∀ r ∈ Ioo (0 : ℝ) 1, γ r ∉ BdM) →
        ∃ (U : Set L.space) (chart : (ℝ × ℝ) × ℝ → L.space),
          CrossSeamTubeCore chart (D '' D.domain) (doublePointSet D D.domain) Γ U ∧
          Nonempty (PLSeamTubeChart L.space chart) ∧
          IsPiecewiseAffineOn (Subtype.val ∘ chart : (ℝ × ℝ) × ℝ → E) spliceCylinder ∧
          chart '' spliceCylinder ⊆ W ∧
          chart '' spliceCylinder ∩ BdM = chart '' spliceEndDisks ∧
          (∀ z ∈ chart '' spliceEndDisks, B ∈ 𝓝[BdM] z) ∧
          chart '' spliceEndDisks ⊆ B ∧ Disjoint U (D '' K) := by
  let _ := combinatorialChartedSpace L hL
  intro D BdM B W Γ hproper hnormal hside hΓ hbuf K hK hKP hclean
    γ hγc hγi hγimg hγ0 hγ1 hγint
  obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, hZ, hDP, hW, hBd⟩ :=
    exists_arc_straightening L hL D BdM W Γ hproper hnormal hside hΓ
      γ hγc hγi hγimg hγ0 hγ1 hγint
  have hΓF : Disjoint Γ (D '' K) :=
    (disjoint_doublePointSet_image_of_clean D hclean).mono_left hΓ
  have hF : IsClosed (D '' K) :=
    (hK.image_of_continuousOn (D.continuousOn.mono hKP)).isClosed
  have hbufΓ : ∀ z ∈ Γ ∩ BdM, B ∈ 𝓝[BdM] z := by
    intro z hz
    obtain ⟨x, hx, -, -, -, hxz, -⟩ := hΓ hz.1
    have hxBd : D x ∈ BdM := by
      rw [hxz]
      exact hz.2
    have hxfr : x ∈ frontier D.domain := hproper.subset ⟨hx, hxBd⟩
    exact hbuf z ⟨x, hxfr, hxz⟩
  exact exists_tube_of_straightening_avoiding L hL hΓ hF hΓF
    hN hΩ hΦ hτ hcore hcoreimg hZ hDP hW hBd hbufΓ

end RauzyN4.AnnularBoundaryArcTube


import RauzyN4.SurfaceArcDiskNeighborhood
import RauzyN4.ProperArcRectangleCoordinates

/-!
The actual proper arc in the actual finite surface has a narrow PL
rectangle neighborhood.  Its central line is exactly the original
arc, and its two ends lie on the specified original boundary regions.
Only the two ends meet the surface boundary.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceProperArcStrip

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private abbrev Rect := ProperArcRectangleCoordinates.rectangle
private abbrev Rim := ProperArcRectangleCoordinates.rim

theorem image_mem_nhdsWithin
    {P U : Set E} {Q : Set F} {f : E → F} (hf : IsPLHomeomorphOn f P Q)
    {x : E} (hx : x ∈ P) (hU : U ∈ 𝓝[P] x) : f '' U ∈ 𝓝[Q] (f x) := by
  let a : P := ⟨x, hx⟩
  let b : Q := hf.homeomorph a
  have hUa : ((↑) : P → E) ⁻¹' U ∈ 𝓝 a := preimage_coe_mem_nhds_subtype.mpr hU
  have hUa' : ((↑) : P → E) ⁻¹' U ∈ 𝓝 (hf.homeomorph.symm b) := by
    change ((↑) : P → E) ⁻¹' U ∈ 𝓝 (hf.homeomorph.symm (hf.homeomorph a))
    rw [hf.homeomorph.symm_apply_apply]
    exact hUa
  have hn := hf.homeomorph.symm.continuous.continuousAt.preimage_mem_nhds hUa'
  have hs : hf.homeomorph.symm ⁻¹' (((↑) : P → E) ⁻¹' U) ⊆
      ((↑) : Q → F) ⁻¹' (f '' U) := by
    intro z hz
    exact ⟨(hf.homeomorph.symm z).val, hz,
      congrArg Subtype.val (hf.homeomorph.apply_symm_apply z)⟩
  exact preimage_coe_mem_nhds_subtype.mp (Filter.mem_of_superset hn hs)

theorem exists_small_end_slices
    {D B Z₀ Z₁ : Set E} {G : ℝ × ℝ → E}
    (hG : IsPLHomeomorphOn G Rect D) (hGB : G '' Rim = B)
    (h₀ : Z₀ ∈ 𝓝[B] (G (0, 0))) (h₁ : Z₁ ∈ 𝓝[B] (G (1, 0))) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (∀ t ∈ Icc (-ε) ε, G (0, t) ∈ Z₀) ∧
      ∀ t ∈ Icc (-ε) ε, G (1, t) ∈ Z₁ := by
  have hc (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun t : ℝ => G (a, t)) 0 := by
    have hcI : ContinuousOn (fun t : ℝ => G (a, t)) (Icc (-1 : ℝ) 1) :=
      hG.isPiecewiseAffineOn.continuousOn.comp (by fun_prop)
        (fun t ht => ⟨ha, ht⟩)
    exact hcI.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨O₀, hO₀, hxO₀, hO₀Z⟩ := mem_nhdsWithin.mp h₀
  obtain ⟨O₁, hO₁, hxO₁, hO₁Z⟩ := mem_nhdsWithin.mp h₁
  have hpre₀ : (fun t : ℝ => G (0, t)) ⁻¹' O₀ ∈ 𝓝 (0 : ℝ) :=
    (hc 0 (by norm_num)).preimage_mem_nhds (hO₀.mem_nhds hxO₀)
  have hpre₁ : (fun t : ℝ => G (1, t)) ⁻¹' O₁ ∈ 𝓝 (0 : ℝ) :=
    (hc 1 (by norm_num)).preimage_mem_nhds (hO₁.mem_nhds hxO₁)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre₀ hpre₁)
  let ε : ℝ := min δ 1 / 2
  have hε : 0 < ε := half_pos (lt_min hδ zero_lt_one)
  have hεδ : ε < δ :=
    (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left δ 1)
  have hε1 : ε < 1 :=
    (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right δ 1)
  have htin (t : ℝ) (ht : t ∈ Icc (-ε) ε) : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr ht).trans_lt hεδ
  have htI (t : ℝ) (ht : t ∈ Icc (-ε) ε) : t ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨ε, hε, hε1, ?_, ?_⟩
  · intro t ht
    exact hO₀Z ⟨(hδsub (htin t ht)).1,
      hGB.subset ⟨(0, t), Or.inr ⟨Or.inl rfl, htI t ht⟩, rfl⟩⟩
  · intro t ht
    exact hO₁Z ⟨(hδsub (htin t ht)).2,
      hGB.subset ⟨(1, t), Or.inr ⟨Or.inr rfl, htI t ht⟩, rfl⟩⟩

/-- The two actual end regions are a closed disjoint partition of
the original intrinsic boundary.  All neighborhood and strip data
are produced internally. -/
theorem exists_actual_strip_with_ends
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {A : Set E} {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) A) (hAK : A ⊆ K.space)
    (hproper : A ∩ (boundaryComplex 2 K).space = {γ 0, γ 1})
    {Z₀ Z₁ : Set E} (hZ₀ : IsClosed Z₀) (hZ₁ : IsClosed Z₁)
    (hZ : Z₀ ∪ Z₁ = (boundaryComplex 2 K).space) (hdis : Disjoint Z₀ Z₁)
    (hγ₀ : γ 0 ∈ Z₀) (hγ₁ : γ 1 ∈ Z₁) :
    ∃ (W : Set E) (ρ : ℝ × ℝ → E),
      IsPLHomeomorphOn ρ Rect W ∧ W ⊆ K.space ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ρ (t, 0) = γ t) ∧
      (∀ p ∈ Rect, ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ρ (0, s) ∈ Z₀) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ρ (1, s) ∈ Z₁) ∧
      ∀ x ∈ A, W ∈ 𝓝[K.space] x := by
  obtain ⟨M, hMfin, hM, hMK, hAM, hMnhds, hMproper, hBdnhds⟩ :=
    SurfaceArcDiskNeighborhood.exists_actual_disk_neighborhood K hK hγ hAK hproper
  letI : Finite M.faces := hMfin.to_subtype
  obtain ⟨r, hr⟩ := hM
  have hMrim : r '' stdSimplexBoundary 2 = (boundaryComplex 2 M).space :=
    hr.image_stdSimplexBoundary_eq_boundaryComplex M rfl
  have hmeet : A ∩ (r '' stdSimplexBoundary 2) = {γ 0, γ 1} := by
    rw [hMrim]
    exact hMproper
  obtain ⟨G, hG, hGcore, hGrim⟩ :=
    ProperArcRectangleCoordinates.exists_rectangle_fixing_arc hr hγ hAM hmeet
  rw [hMrim] at hGrim
  have hG₀ : G (0, 0) = γ 0 := hGcore 0 (by norm_num)
  have hG₁ : G (1, 0) = γ 1 := hGcore 1 (by norm_num)
  have h₀ : Z₀ ∈ 𝓝[(boundaryComplex 2 M).space] (G (0, 0)) := by
    rw [hG₀]
    obtain ⟨O, hO, hxO, hOB⟩ := mem_nhdsWithin.mp (hBdnhds (γ 0) (Or.inl rfl))
    refine mem_nhdsWithin.mpr ⟨O \ Z₁, hO.sdiff hZ₁,
      ⟨hxO, fun h => disjoint_left.mp hdis hγ₀ h⟩, ?_⟩
    rintro y ⟨hyO, hyB⟩
    exact (hZ.symm.subset (hOB ⟨hyO.1, hyB⟩)).resolve_right hyO.2
  have h₁ : Z₁ ∈ 𝓝[(boundaryComplex 2 M).space] (G (1, 0)) := by
    rw [hG₁]
    obtain ⟨O, hO, hxO, hOB⟩ := mem_nhdsWithin.mp (hBdnhds (γ 1) (Or.inr rfl))
    refine mem_nhdsWithin.mpr ⟨O \ Z₀, hO.sdiff hZ₀,
      ⟨hxO, fun h => disjoint_left.mp hdis h hγ₁⟩, ?_⟩
    rintro y ⟨hyO, hyB⟩
    exact (hZ.symm.subset (hOB ⟨hyO.1, hyB⟩)).resolve_left hyO.2
  obtain ⟨ε, hε, hε1, hends₀, hends₁⟩ := exists_small_end_slices hG hGrim h₀ h₁
  let Pε : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-ε) ε
  have hPε : IsPolyhedron Pε := isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  have hsmall : Pε ⊆ Rect := by
    rintro p ⟨hp, ht⟩
    exact ⟨hp, by constructor <;> linarith [ht.1, ht.2]⟩
  have htime : IsPLHomeomorphOn (fun s : ℝ => ε * s) (Icc (-1 : ℝ) 1) (Icc (-ε) ε) := by
    have h := isPLHomeomorphOn_mul_add_Icc (m := ε) (c := 0) (a := -1) (b := 1)
      (a' := -ε) (b' := ε) hε (by ring) (by ring)
    exact h.congr (fun s _ => by change ε * s = ε * s + 0; rw [add_zero])
  let W : Set E := G '' Pε
  let ρ : ℝ × ℝ → E := fun p => G (p.1, ε * p.2)
  have hρ : IsPLHomeomorphOn ρ Rect W :=
    (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.prodMap htime).trans
      (hG.restrict hPε hsmall)
  have hWM : W ⊆ M.space := image_subset_iff.mpr (hG.bijOn.mapsTo.mono_left hsmall)
  have hscale (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : ε * s ∈ Icc (-ε) ε := by
    constructor <;> nlinarith [hs.1, hs.2]
  have hρcore (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ρ (t, 0) = γ t := by
    change G (t, ε * 0) = γ t
    rw [mul_zero, hGcore t ht]
  have hρ₀ (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : ρ (0, s) ∈ Z₀ :=
    hends₀ (ε * s) (hscale s hs)
  have hρ₁ (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : ρ (1, s) ∈ Z₁ :=
    hends₁ (ε * s) (hscale s hs)
  refine ⟨W, ρ, hρ, hWM.trans hMK, hρcore, ?_, hρ₀, hρ₁, ?_⟩
  · intro p hp
    constructor
    · intro hyK
      have hyM : ρ p ∈ (boundaryComplex 2 M).space :=
        inter_boundaryComplex_space_subset_of_subset K M hK
          (show IsPLBall 2 M.space from ⟨r, hr⟩).isCombinatorialManifoldWithBoundary hMK
          ⟨hWM (hρ.bijOn.mapsTo hp), hyK⟩
      obtain ⟨q, hq, hqeq⟩ := hGrim.symm.subset hyM
      have hscaled : (p.1, ε * p.2) ∈ Rect := hsmall ⟨hp.1, hscale p.2 hp.2⟩
      change G q = G (p.1, ε * p.2) at hqeq
      have heq := hG.bijOn.injOn (ProperArcRectangleCoordinates.rim_subset_rectangle hq)
        hscaled hqeq
      rw [heq] at hq
      rcases hq with hh | hv
      · have ht := hscale p.2 hp.2
        rcases hh.2 with hm | hp1
        · have he : ε * p.2 = -1 := hm
          linarith [ht.1]
        · have he : ε * p.2 = 1 := hp1
          linarith [ht.2]
      · exact hv.1
    · rintro (h0 | h1)
      · have heq : p = (0, p.2) := Prod.ext h0 rfl
        rw [heq]
        exact hZ.subset (Or.inl (hρ₀ p.2 hp.2))
      · have heq : p = (1, p.2) := Prod.ext h1 rfl
        rw [heq]
        exact hZ.subset (Or.inr (hρ₁ p.2 hp.2))
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := hγ.bijOn.surjOn hx
    have hPnhds : Pε ∈ 𝓝[Rect] (t, (0 : ℝ)) := by
      refine mem_nhdsWithin.mpr ⟨univ ×ˢ Ioo (-ε) ε, isOpen_univ.prod isOpen_Ioo,
        ⟨mem_univ _, neg_lt_zero.mpr hε, hε⟩, ?_⟩
      rintro z ⟨hzO, hzP⟩
      exact ⟨hzP.1, hzO.2.1.le, hzO.2.2.le⟩
    have hWnhds : W ∈ 𝓝[M.space] (γ t) := by
      have h := image_mem_nhdsWithin hG (show (t, (0 : ℝ)) ∈ Rect from ⟨ht, by norm_num⟩) hPnhds
      rwa [hGcore t ht] at h
    have hle : 𝓝[K.space] (γ t) ≤ 𝓝[M.space] (γ t) :=
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
        (hMnhds (γ t) (hγ.bijOn.mapsTo ht)))
    exact hle hWnhds

end RauzyN4.SurfaceProperArcStrip

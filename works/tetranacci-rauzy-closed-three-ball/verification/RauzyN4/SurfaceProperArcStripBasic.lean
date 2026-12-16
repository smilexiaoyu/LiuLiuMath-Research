import RauzyN4.SurfaceProperArcStrip

/-!
Every actual proper PL arc in a finite surface has a rectangular
neighborhood with its entire original parameter fixed.  The two
endpoints need not lie on different boundary components.  This is
needed to synchronize the two horizontal faces of a spanning disk
before performing the same wall-preserving cut in dimension three.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.SurfaceProperArcStrip

namespace RauzyN4.SurfaceProperArcStripBasic

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Rect := ProperArcRectangleCoordinates.rectangle
private abbrev Rim := ProperArcRectangleCoordinates.rim

/-- The actual disk neighborhood, the relative endpoint neighborhoods
and the positive transverse width are all produced internally. -/
theorem exists_actual_strip
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {A : Set E} {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) A) (hAK : A ⊆ K.space)
    (hproper : A ∩ (boundaryComplex 2 K).space = {γ 0, γ 1}) :
    ∃ (W : Set E) (ρ : ℝ × ℝ → E),
      IsPLHomeomorphOn ρ Rect W ∧ W ⊆ K.space ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ρ (t, 0) = γ t) ∧
      (∀ p ∈ Rect, ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1) ∧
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
  have h₀ : (boundaryComplex 2 K).space ∈
      𝓝[(boundaryComplex 2 M).space] (G (0, 0)) := by
    rw [hG₀]
    exact hBdnhds (γ 0) (Or.inl rfl)
  have h₁ : (boundaryComplex 2 K).space ∈
      𝓝[(boundaryComplex 2 M).space] (G (1, 0)) := by
    rw [hG₁]
    exact hBdnhds (γ 1) (Or.inr rfl)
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
  have hρ₀ (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : ρ (0, s) ∈ (boundaryComplex 2 K).space :=
    hends₀ (ε * s) (hscale s hs)
  have hρ₁ (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : ρ (1, s) ∈ (boundaryComplex 2 K).space :=
    hends₁ (ε * s) (hscale s hs)
  refine ⟨W, ρ, hρ, hWM.trans hMK, hρcore, ?_, ?_⟩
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
        exact hρ₀ p.2 hp.2
      · have heq : p = (1, p.2) := Prod.ext h1 rfl
        rw [heq]
        exact hρ₁ p.2 hp.2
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

end RauzyN4.SurfaceProperArcStripBasic

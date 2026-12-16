import RauzyN4.SurfaceProperArcStrip
import RauzyN4.PlanarAnnulusSource
import RauzyN4.ActualAnnularMeridian

/-!
The actual height-preserving crossing of an actual annulus has a
proper narrow rectangle.  The boundary partition and all local disk
and strip geometry are derived from the annulus parameter itself.
The final consumer applies directly to the constructed meridian.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularProperArcStrip

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1
private abbrev Rect := ProperArcRectangleCoordinates.rectangle

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

/-- The end circles and the properness of the crossing are internal
consequences of the actual annular coordinate and its height equation. -/
theorem exists_for_actual_annulus
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ Cylinder K.space)
    {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) (γ '' Icc (0 : ℝ) 1))
    (hγK : MapsTo γ (Icc (0 : ℝ) 1) K.space)
    (hheight : ∀ t ∈ Icc (0 : ℝ) 1,
      (Function.invFunOn φ Cylinder (γ t)).2 = t) :
    ∃ (W : Set E) (ρ : ℝ × ℝ → E),
      IsPLHomeomorphOn ρ Rect W ∧ W ⊆ K.space ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ρ (t, 0) = γ t) ∧
      (∀ p ∈ Rect, ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ρ (0, s) ∈ φ '' (Circle ×ˢ {(0 : ℝ)})) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ρ (1, s) ∈ φ '' (Circle ×ˢ {(1 : ℝ)})) ∧
      (∀ x ∈ γ '' Icc (0 : ℝ) 1, W ∈ 𝓝[K.space] x) ∧
      (fun s : ℝ => ρ (0, s)) '' Icc (-1 : ℝ) 1 ∈
        𝓝[φ '' (Circle ×ˢ {(0 : ℝ)})] (γ 0) ∧
      (fun s : ℝ => ρ (1, s)) '' Icc (-1 : ℝ) 1 ∈
        𝓝[φ '' (Circle ×ˢ {(1 : ℝ)})] (γ 1) := by
  obtain ⟨hK, hKbd⟩ :=
    PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hφ
  let Z₀ : Set E := φ '' (Circle ×ˢ {(0 : ℝ)})
  let Z₁ : Set E := φ '' (Circle ×ˢ {(1 : ℝ)})
  have hendC (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      Circle ×ˢ {a} ⊆ Cylinder := by
    intro p hp
    have hpa : p.2 = a := hp.2
    exact ⟨hp.1, hpa.symm ▸ ha⟩
  have hZ₀closed : IsClosed Z₀ :=
    ((circle_isPLSphere.isPolyhedron.isCompact.prod
      (show IsCompact ({(0 : ℝ)} : Set ℝ) from isCompact_singleton)).image_of_continuousOn
        (hφ.isPiecewiseAffineOn.continuousOn.mono (hendC 0 (by norm_num)))).isClosed
  have hZ₁closed : IsClosed Z₁ :=
    ((circle_isPLSphere.isPolyhedron.isCompact.prod
      (show IsCompact ({(1 : ℝ)} : Set ℝ) from isCompact_singleton)).image_of_continuousOn
        (hφ.isPiecewiseAffineOn.continuousOn.mono (hendC 1 (by norm_num)))).isClosed
  have hZ : Z₀ ∪ Z₁ = (boundaryComplex 2 K).space := by
    rw [hKbd]
    apply Subset.antisymm
    · rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, ⟨hp.1, Or.inl hp.2⟩, rfl⟩
      · exact ⟨p, ⟨hp.1, Or.inr hp.2⟩, rfl⟩
    · rintro x ⟨p, hp, rfl⟩
      rcases hp.2 with h0 | h1
      · exact Or.inl ⟨p, ⟨hp.1, h0⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp.1, h1⟩, rfl⟩
  have hdis : Disjoint Z₀ Z₁ := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
    have hpC := hendC 0 (by norm_num) hp
    have hqC := hendC 1 (by norm_num) hq
    have heq := hφ.bijOn.injOn hpC hqC (hpx.trans hqx.symm)
    have hh := congrArg Prod.snd heq
    have hp0 : p.2 = 0 := hp.2
    have hq1 : q.2 = 1 := hq.2
    rw [hp0, hq1] at hh
    norm_num at hh
  have hγend (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      γ a ∈ φ '' (Circle ×ˢ {a}) := by
    let p := Function.invFunOn φ Cylinder (γ a)
    have hpC : p ∈ Cylinder := hφ.symm.bijOn.mapsTo (hγK ha)
    exact ⟨p, ⟨hpC.1, hheight a ha⟩, hφ.bijOn.invOn_invFunOn.2 (hγK ha)⟩
  have hγ₀ : γ 0 ∈ Z₀ := hγend 0 (by norm_num)
  have hγ₁ : γ 1 ∈ Z₁ := hγend 1 (by norm_num)
  have hproper : (γ '' Icc (0 : ℝ) 1) ∩ (boundaryComplex 2 K).space =
      {γ 0, γ 1} := by
    apply Subset.antisymm
    · rintro x ⟨⟨t, ht, rfl⟩, hx⟩
      obtain ⟨p, hp, hpe⟩ := hKbd.subset hx
      have hpC : p ∈ Cylinder := by
        rcases hp.2 with h0 | h1
        · exact ⟨hp.1, (show p.2 = 0 from h0).symm ▸ (by norm_num)⟩
        · exact ⟨hp.1, (show p.2 = 1 from h1).symm ▸ (by norm_num)⟩
      have hinv : Function.invFunOn φ Cylinder (γ t) = p := by
        rw [← hpe]
        exact hφ.bijOn.invOn_invFunOn.1 hpC
      have htvalue : t = p.2 :=
        (hheight t ht).symm.trans (congrArg Prod.snd hinv)
      rcases hp.2 with h0 | h1
      · exact Or.inl (congrArg γ (htvalue.trans h0))
      · exact Or.inr (congrArg γ (htvalue.trans h1))
    · rintro x (hx | hx)
      · have hxeq : x = γ 0 := hx
        rw [hxeq]
        exact ⟨mem_image_of_mem γ (by norm_num), hZ.subset (Or.inl hγ₀)⟩
      · have hxeq : x = γ 1 := hx
        rw [hxeq]
        exact ⟨mem_image_of_mem γ (by norm_num), hZ.subset (Or.inr hγ₁)⟩
  obtain ⟨W, ρ, hρ, hWK, hcore, hproperρ, hend₀, hend₁, hnhds⟩ :=
    SurfaceProperArcStrip.exists_actual_strip_with_ends K hK hγ
      (image_subset_iff.mpr hγK) hproper hZ₀closed hZ₁closed hZ hdis hγ₀ hγ₁
  have hZ₀K : Z₀ ⊆ K.space := fun _ hx =>
    boundaryComplex_space_subset 2 K (hZ.subset (Or.inl hx))
  have hZ₁K : Z₁ ⊆ K.space := fun _ hx =>
    boundaryComplex_space_subset 2 K (hZ.subset (Or.inr hx))
  refine ⟨W, ρ, hρ, hWK, hcore, hproperρ, hend₀, hend₁, hnhds, ?_, ?_⟩
  · have hW : W ∈ 𝓝[Z₀] (γ 0) :=
      (nhdsWithin_mono _ hZ₀K) (hnhds (γ 0) (mem_image_of_mem γ (by norm_num)))
    apply Filter.mem_of_superset (Filter.inter_mem hW self_mem_nhdsWithin)
    rintro y ⟨hyW, hyZ⟩
    obtain ⟨p, hp, hpy⟩ := hρ.bijOn.surjOn hyW
    have hpb : ρ p ∈ (boundaryComplex 2 K).space :=
      hpy.symm ▸ hZ.subset (Or.inl hyZ)
    rcases (hproperρ p hp).mp hpb with h0 | h1
    · exact ⟨p.2, hp.2, (congrArg ρ (show p = (0, p.2) from Prod.ext h0 rfl)).symm.trans hpy⟩
    · have heq : p = (1, p.2) := Prod.ext h1 rfl
      have hyZ₁ : y ∈ Z₁ := by
        rw [← hpy, heq]
        exact hend₁ p.2 hp.2
      exact False.elim (disjoint_left.mp hdis hyZ hyZ₁)
  · have hW : W ∈ 𝓝[Z₁] (γ 1) :=
      (nhdsWithin_mono _ hZ₁K) (hnhds (γ 1) (mem_image_of_mem γ (by norm_num)))
    apply Filter.mem_of_superset (Filter.inter_mem hW self_mem_nhdsWithin)
    rintro y ⟨hyW, hyZ⟩
    obtain ⟨p, hp, hpy⟩ := hρ.bijOn.surjOn hyW
    have hpb : ρ p ∈ (boundaryComplex 2 K).space :=
      hpy.symm ▸ hZ.subset (Or.inr hyZ)
    rcases (hproperρ p hp).mp hpb with h0 | h1
    · have heq : p = (0, p.2) := Prod.ext h0 rfl
      have hyZ₀ : y ∈ Z₀ := by
        rw [← hpy, heq]
        exact hend₀ p.2 hp.2
      exact False.elim (disjoint_left.mp hdis hyZ₀ hyZ)
    · exact ⟨p.2, hp.2, (congrArg ρ (show p = (1, p.2) from Prod.ext h1 rfl)).symm.trans hpy⟩

end RauzyN4.AnnularProperArcStrip

namespace RauzyN4.ActualAnnularMeridian

open RauzyN4.AnnularProperArcStrip

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The required rectangle about the already constructed meridian's
actual crossing is produced with its original pointwise parameter. -/
theorem Data.exists_actual_crossing_strip
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    {C : RelativeAnnulusCutCore.Data N
      (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) U}
    {S : RelativeAnnulusSeam.Coordinates C} (D : Data S) :
    ∃ (W : Set E) (ρ : ℝ × ℝ → E),
      IsPLHomeomorphOn ρ ProperArcRectangleCoordinates.rectangle W ∧
      W ⊆ S.trace0.space ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ρ (t, 0) = D.crossing t) ∧
      (∀ p ∈ ProperArcRectangleCoordinates.rectangle,
        ρ p ∈ (boundaryComplex 2 S.trace0).space ↔ p.1 = 0 ∨ p.1 = 1) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1,
        ρ (0, s) ∈ S.trace0Map '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1,
        ρ (1, s) ∈ S.trace0Map '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})) ∧
      (∀ x ∈ D.crossing '' Icc (0 : ℝ) 1, W ∈ 𝓝[S.trace0.space] x) ∧
      (fun s : ℝ => ρ (0, s)) '' Icc (-1 : ℝ) 1 ∈
        𝓝[S.trace0Map '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})] (D.crossing 0) ∧
      (fun s : ℝ => ρ (1, s)) '' Icc (-1 : ℝ) 1 ∈
        𝓝[S.trace0Map '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})] (D.crossing 1) := by
  letI : Finite S.trace0.faces := S.finite_trace0.to_subtype
  exact exists_for_actual_annulus S.trace0 S.trace0_product
    D.crossing_homeomorph D.crossing_in_trace D.crossing_height

end RauzyN4.ActualAnnularMeridian

import RauzyN4.BoundaryBicollarSides
import RauzyN4.BoundaryDiskCollarExtension

/-!
Extend a specified boundary bicollar of the rim of a proper disk
to a centered prism on the same actual three-ball.  The actual ball
split, the side choice, both complementary caps and both extensions
are produced internally.  The complete given bicollar is retained
pointwise, rather than replaced by an unspecified collar.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PrescribedDiskPrism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2

private theorem reflection_interval (a b : ℝ) :
    IsPLHomeomorphOn (fun t : ℝ => -t) (Icc a b) (Icc (-b) (-a)) := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (-LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap isHPolytope_Icc)
  refine ⟨?_, fun _ _ _ _ h => neg_injective h, ?_⟩
  · intro t ht
    exact ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  · intro t ht
    refine ⟨-t, ?_, neg_neg t⟩
    constructor <;> linarith [ht.1, ht.2]

private theorem assemble_halves
    (A KLo KHi : Geometry.SimplicialComplex ℝ E)
    [Finite A.faces] [Finite KLo.faces] [Finite KHi.faces]
    (hA : IsPLBall 2 A.space) (hKLo : IsPLBall 3 KLo.space) (hKHi : IsPLBall 3 KHi.space)
    (hDLo : A.space ⊆ (boundaryComplex 3 KLo).space)
    (hDHi : A.space ⊆ (boundaryComplex 3 KHi).space)
    (hinter : KLo.space ∩ KHi.space = A.space)
    {W : Set E} (ρ : E × ℝ → E)
    (hρ : IsPLHomeomorphOn ρ ((boundaryComplex 2 A).space ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ (boundaryComplex 2 A).space, ρ (x, 0) = x)
    (hmeet : W ∩ A.space = (boundaryComplex 2 A).space)
    (hsideLo : MapsTo ρ ((boundaryComplex 2 A).space ×ˢ Icc (-1 : ℝ) 0)
      (boundaryComplex 3 KLo).space)
    (hsideHi : MapsTo ρ ((boundaryComplex 2 A).space ×ˢ Icc (0 : ℝ) 1)
      (boundaryComplex 3 KHi).space) :
    ∃ F : E × ℝ → E,
      IsPLHomeomorphOn F (A.space ×ˢ Icc (-1 : ℝ) 1) (KLo.space ∪ KHi.space) ∧
      (∀ x ∈ A.space, F (x, 0) = x) ∧
      EqOn F ρ ((boundaryComplex 2 A).space ×ˢ Icc (-1 : ℝ) 1) := by
  classical
  let J := (boundaryComplex 2 A).space
  letI : Finite (boundaryComplex 2 A).faces := (boundaryComplex_faces_finite 2 A).to_subtype
  have hJpoly : IsPolyhedron J := isPolyhedron_space (boundaryComplex 2 A)
  let WLo := ρ '' (J ×ˢ Icc (-1 : ℝ) 0)
  let WHi := ρ '' (J ×ˢ Icc (0 : ℝ) 1)
  have hsubLo : J ×ˢ Icc (-1 : ℝ) 0 ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans zero_le_one⟩
  have hsubHi : J ×ˢ Icc (0 : ℝ) 1 ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun p hp => ⟨hp.1, (by norm_num : (-1 : ℝ) ≤ 0).trans hp.2.1, hp.2.2⟩
  have hρLo := hρ.restrict (hJpoly.prod isHPolytope_Icc.isPolyhedron) hsubLo
  have hρHi := hρ.restrict (hJpoly.prod isHPolytope_Icc.isPolyhedron) hsubHi
  have hWLoW : WLo ⊆ W := (image_mono hsubLo).trans hρ.image_eq.subset
  have hWHiW : WHi ⊆ W := (image_mono hsubHi).trans hρ.image_eq.subset
  have hWLoD : WLo ∩ A.space = J := by
    apply Subset.antisymm
    · exact fun _ hx => hmeet.subset ⟨hWLoW hx.1, hx.2⟩
    · intro x hx
      exact ⟨⟨(x, 0), ⟨hx, by norm_num⟩, hzero x hx⟩,
        boundaryComplex_space_subset 2 A hx⟩
  have hWHiD : WHi ∩ A.space = J := by
    apply Subset.antisymm
    · exact fun _ hx => hmeet.subset ⟨hWHiW hx.1, hx.2⟩
    · intro x hx
      exact ⟨⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩, hzero x hx⟩,
        boundaryComplex_space_subset 2 A hx⟩
  let wLo : E × ℝ → E := fun p => ρ (p.1, -p.2)
  have hneg : IsPLHomeomorphOn (fun t : ℝ => -t) (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 0) := by
    simpa only [neg_zero] using reflection_interval 0 1
  have hwLo : IsPLHomeomorphOn wLo (J ×ˢ Icc (0 : ℝ) 1) WLo :=
    (hJpoly.isPLHomeomorphOn_id.prodMap hneg).trans hρLo
  have hwLo0 : ∀ x ∈ J, wLo (x, 0) = x := by
    intro x hx
    change ρ (x, -(0 : ℝ)) = x
    rw [neg_zero]
    exact hzero x hx
  have hWLoBd : WLo ⊆ (boundaryComplex 3 KLo).space := by
    rintro y ⟨p, hp, rfl⟩
    exact hsideLo hp
  have hWHiBd : WHi ⊆ (boundaryComplex 3 KHi).space := by
    rintro y ⟨p, hp, rfl⟩
    exact hsideHi hp
  obtain ⟨FLo, hFLo, hFLo0, _, hFLowall⟩ := BoundaryDiskCollarExtension.exists_extension
    KLo A hKLo hA hDLo wLo hwLo hwLo0 hWLoBd hWLoD
  obtain ⟨FHi, hFHi, hFHi0, _, hFHiwall⟩ := BoundaryDiskCollarExtension.exists_extension
    KHi A hKHi hA hDHi ρ hρHi hzero hWHiBd hWHiD
  let PLo := A.space ×ˢ Icc (-1 : ℝ) 0
  let PHi := A.space ×ˢ Icc (0 : ℝ) 1
  have hPLo : IsPolyhedron PLo := (isPolyhedron_space A).prod isHPolytope_Icc.isPolyhedron
  have hPHi : IsPolyhedron PHi := (isPolyhedron_space A).prod isHPolytope_Icc.isPolyhedron
  let GLo : E × ℝ → E := fun p => FLo (p.1, -p.2)
  have hneg' : IsPLHomeomorphOn (fun t : ℝ => -t) (Icc (-1 : ℝ) 0) (Icc (0 : ℝ) 1) := by
    simpa only [neg_zero, neg_neg] using reflection_interval (-1) 0
  have hGLo : IsPLHomeomorphOn GLo PLo KLo.space :=
    ((isPolyhedron_space A).isPLHomeomorphOn_id.prodMap hneg').trans hFLo
  have hGLo0 (x : E) (hx : x ∈ A.space) : GLo (x, 0) = x := by
    change FLo (x, -(0 : ℝ)) = x
    rw [neg_zero]
    exact hFLo0 x hx
  have hglue : EqOn GLo FHi (PLo ∩ PHi) := by
    intro p hp
    have ht : p.2 = 0 := le_antisymm hp.1.2.2 hp.2.2.1
    have he : p = (p.1, (0 : ℝ)) := Prod.ext rfl ht
    rw [he, hGLo0 _ hp.1.1, hFHi0 _ hp.2.1]
  have hsurj : SurjOn GLo (PLo ∩ PHi) (KLo.space ∩ KHi.space) := by
    intro y hy
    have hyA : y ∈ A.space := hinter.subset hy
    exact ⟨(y, 0), ⟨⟨hyA, by norm_num⟩, hyA, by norm_num⟩, hGLo0 y hyA⟩
  obtain ⟨F, hF, hFleft, hFright⟩ :=
    exists_isPLHomeomorphOn_union hPLo hPHi hGLo hFHi hglue hsurj
  have hsource : PLo ∪ PHi = A.space ×ˢ Icc (-1 : ℝ) 1 := by
    ext p
    change ((p.1 ∈ A.space ∧ -1 ≤ p.2 ∧ p.2 ≤ 0) ∨
      (p.1 ∈ A.space ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)) ↔ p.1 ∈ A.space ∧ -1 ≤ p.2 ∧ p.2 ≤ 1
    constructor
    · rintro (⟨hx, ht0, ht1⟩ | ⟨hx, ht0, ht1⟩)
      · exact ⟨hx, ht0, ht1.trans zero_le_one⟩
      · exact ⟨hx, (by norm_num : (-1 : ℝ) ≤ 0).trans ht0, ht1⟩
    · rintro ⟨hx, ht0, ht1⟩
      rcases le_total p.2 0 with ht | ht
      · exact Or.inl ⟨hx, ht0, ht⟩
      · exact Or.inr ⟨hx, ht, ht1⟩
  rw [hsource] at hF
  refine ⟨F, hF, fun x hx => ?_, fun p hp => ?_⟩
  · exact (hFleft (show (x, (0 : ℝ)) ∈ PLo from ⟨hx, by norm_num⟩)).trans (hGLo0 x hx)
  · have hxA : p.1 ∈ A.space := boundaryComplex_space_subset 2 A hp.1
    by_cases ht : p.2 ≤ 0
    · rw [hFleft (show p ∈ PLo from ⟨hxA, hp.2.1, ht⟩)]
      change FLo (p.1, -p.2) = ρ p
      rw [hFLowall (show (p.1, -p.2) ∈ J ×ˢ Icc (0 : ℝ) 1 from
        ⟨hp.1, by linarith, by linarith [hp.2.1]⟩)]
      change ρ (p.1, -(-p.2)) = ρ p
      rw [neg_neg]
    · rw [hFright (show p ∈ PHi from ⟨hxA, (lt_of_not_ge ht).le, hp.2.2⟩)]
      exact hFHiwall ⟨hp.1, (lt_of_not_ge ht).le, hp.2.2⟩

/-- A prescribed boundary bicollar is extended across the original
proper disk and the whole actual ball, with every boundary-bicollar
point and every middle-disk point fixed as specified. -/
theorem exists_centered_prism_with_prescribed_wall
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsPLBall 3 K.space) (hA : IsPLBall 2 A.space)
    (hAK : A.space ⊆ K.space)
    (hproper : A.space ∩ (boundaryComplex 3 K).space = (boundaryComplex 2 A).space)
    {W : Set E} (ρ : E × ℝ → E)
    (hρ : IsPLHomeomorphOn ρ ((boundaryComplex 2 A).space ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ (boundaryComplex 2 A).space, ρ (x, 0) = x)
    (hWS : W ⊆ (boundaryComplex 3 K).space) :
    ∃ F : E × ℝ → E,
      IsPLHomeomorphOn F (A.space ×ˢ Icc (-1 : ℝ) 1) K.space ∧
      (∀ x ∈ A.space, F (x, 0) = x) ∧
      EqOn F ρ ((boundaryComplex 2 A).space ×ˢ Icc (-1 : ℝ) 1) := by
  classical
  let J := (boundaryComplex 2 A).space
  obtain ⟨r, hr⟩ := hA
  have hAbd : J = r '' Circle := by
    dsimp only [J]
    simpa only [simplexBoundary_stdVertices_space] using
      boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex A hr
  have hA' : IsPLBall 2 A.space := ⟨r, hr⟩
  have hJ : IsPLSphere 1 J := hAbd.symm ▸ hr.isPLSphere_image_stdSimplexBoundary
  obtain ⟨K₀, K₁, hK₀fin, hK₁fin, hK₀, hK₁, hcover, hinter, hD₀, hD₁,
      houter₀, houter₁, _, _⟩ :=
    hK.exists_complex_pair_union_eq_inter_eq_with_boundary_of_boundary_trace
      K hr hAK (hproper.trans hAbd)
  letI : Finite K₀.faces := hK₀fin.to_subtype
  letI : Finite K₁.faces := hK₁fin.to_subtype
  letI : Finite (boundaryComplex 3 K₀).faces := (boundaryComplex_faces_finite 3 K₀).to_subtype
  letI : Finite (boundaryComplex 3 K₁).faces := (boundaryComplex_faces_finite 3 K₁).to_subtype
  have hWD : W ∩ A.space = J := by
    apply Subset.antisymm
    · exact fun _ hx => hproper.subset ⟨hx.2, hWS hx.1⟩
    · intro x hx
      exact ⟨(hzero x hx) ▸ hρ.bijOn.mapsTo ⟨hx, by norm_num⟩,
        boundaryComplex_space_subset 2 A hx⟩
  have hnot₀ : ¬ W ⊆ K₀.space := by
    intro hWK₀
    exact BoundaryBicollarSides.not_disjoint_disk_interior (boundaryComplex 3 K₀)
      (isCombinatorialManifold_boundaryComplex K₀ hK₀.isCombinatorialManifoldWithBoundary)
      hr hAbd hD₀ hρ hzero (fun _ hx => houter₀ ⟨hWK₀ hx, hWS hx⟩) hWD
  have hnot₁ : ¬ W ⊆ K₁.space := by
    intro hWK₁
    exact BoundaryBicollarSides.not_disjoint_disk_interior (boundaryComplex 3 K₁)
      (isCombinatorialManifold_boundaryComplex K₁ hK₁.isCombinatorialManifoldWithBoundary)
      hr hAbd hD₁ hρ hzero (fun _ hx => houter₁ ⟨hWK₁ hx, hWS hx⟩) hWD
  have hcoverW : W ⊆ K₀.space ∪ K₁.space :=
    hWS.trans ((boundaryComplex_space_subset 3 K).trans hcover.symm.subset)
  have hmeet : W ∩ (K₀.space ∩ K₁.space) = J := by rw [hinter]; exact hWD
  have ha : (W \ K₁.space).Nonempty := by
    obtain ⟨x, hx, hn⟩ := not_subset.mp hnot₁
    exact ⟨x, hx, hn⟩
  have hb : (W \ K₀.space).Nonempty := by
    obtain ⟨x, hx, hn⟩ := not_subset.mp hnot₀
    exact ⟨x, hx, hn⟩
  have hcases := BoundaryBicollarSides.closed_cover_half_images hρ hJ hzero
    (isPolyhedron_space K₀).isClosed (isPolyhedron_space K₁).isClosed hcoverW hmeet ha hb
  rcases hcases with ⟨hpos, hneg⟩ | ⟨hpos, hneg⟩
  · have hm : MapsTo ρ (J ×ˢ Icc (-1 : ℝ) 0) (boundaryComplex 3 K₀).space := by
      intro p hp
      have h := hneg.subset ⟨p, hp, rfl⟩
      exact houter₀ ⟨h.2, hWS h.1⟩
    have hp : MapsTo ρ (J ×ˢ Icc (0 : ℝ) 1) (boundaryComplex 3 K₁).space := by
      intro p hp
      have h := hpos.subset ⟨p, hp, rfl⟩
      exact houter₁ ⟨h.2, hWS h.1⟩
    obtain ⟨F, hF, hF0, hFW⟩ := assemble_halves A K₀ K₁ hA' hK₀ hK₁ hD₀ hD₁
      hinter ρ hρ hzero hWD hm hp
    exact ⟨F, hcover ▸ hF, hF0, hFW⟩
  · have hm : MapsTo ρ (J ×ˢ Icc (-1 : ℝ) 0) (boundaryComplex 3 K₁).space := by
      intro p hp
      have h := hneg.subset ⟨p, hp, rfl⟩
      exact houter₁ ⟨h.2, hWS h.1⟩
    have hp : MapsTo ρ (J ×ˢ Icc (0 : ℝ) 1) (boundaryComplex 3 K₀).space := by
      intro p hp
      have h := hpos.subset ⟨p, hp, rfl⟩
      exact houter₀ ⟨h.2, hWS h.1⟩
    have hin : K₁.space ∩ K₀.space = A.space := by rw [inter_comm]; exact hinter
    obtain ⟨F, hF, hF0, hFW⟩ := assemble_halves A K₁ K₀ hA' hK₁ hK₀ hD₁ hD₀
      hin ρ hρ hzero hWD hm hp
    have hc : K₁.space ∪ K₀.space = K.space := by rw [union_comm]; exact hcover
    exact ⟨F, hc ▸ hF, hF0, hFW⟩

end RauzyN4.PrescribedDiskPrism

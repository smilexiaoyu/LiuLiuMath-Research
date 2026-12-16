import RauzyN4.AnnularStripComplement
import RauzyN4.CircleComplementaryParameter
import RauzyN4.MarkedQuadrilateral

/-!
The literal complement of an actual proper strip in an actual
annulus is parameterized by a square.  All four boundary arc
parameters are retained pointwise, so adjacent annular faces can
use one shared parameter on their common complementary circle arc.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.AnnularStripComplement

namespace RauzyN4.AnnularStripRectangle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J

private theorem end_parameter {W : Set E} {ρ : ℝ × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ Rect W) {c : ℝ} (hc : c ∈ I) :
    IsPLHomeomorphOn (fun s => ρ (c, s)) J (endArc ρ c) := by
  have hi : IsPLHomeomorphOn (fun s : ℝ => (c, s)) J (({c} : Set ℝ) ×ˢ J) := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      ((isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.const ℝ ℝ c)
        isHPolytope_Icc).prod_mk
          isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.isPiecewiseAffineOn)
    refine ⟨fun s hs => ⟨rfl, hs⟩, ?_, ?_⟩
    · intro s _ t _ h
      exact congrArg Prod.snd h
    · rintro ⟨x, s⟩ ⟨hx, hs⟩
      exact ⟨s, hs, Prod.ext hx.symm rfl⟩
  have hsub : ({c} : Set ℝ) ×ˢ J ⊆ Rect := by
    rintro p ⟨hp, ht⟩
    exact ⟨(show p.1 = c from hp).symm ▸ hc, ht⟩
  have h := hi.trans (hρ.restrict
    ((isHPolytope_singleton c).isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  have he : ρ '' (({c} : Set ℝ) ×ˢ J) = endArc ρ c := by
    rw [← hi.image_eq, image_image]
    rfl
  exact he ▸ h

private theorem side_parameter {W : Set E} {ρ : ℝ × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ Rect W) {s : ℝ} (hs : s ∈ J) :
    IsPLHomeomorphOn (fun t => ρ (t, s)) I (sideArc ρ s) := by
  have hi : IsPLHomeomorphOn (fun t : ℝ => (t, s)) I (I ×ˢ ({s} : Set ℝ)) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const s
  have hsub : I ×ˢ ({s} : Set ℝ) ⊆ Rect := by
    rintro p ⟨hp, ht⟩
    exact ⟨hp, (show p.2 = s from ht).symm ▸ hs⟩
  have h := hi.trans (hρ.restrict
    (isHPolytope_Icc.isPolyhedron.prod (isHPolytope_singleton s).isPolyhedron) hsub)
  have he : ρ '' (I ×ˢ ({s} : Set ℝ)) = sideArc ρ s := by
    rw [← hi.image_eq, image_image]
    rfl
  exact he ▸ h

/-- Both end-complement parameters are constructed internally.  A
caller gluing adjacent faces can choose these once for each common
circle and then use `exists_square_preserving_end_parameters`. -/
theorem exists_end_complement_parameters
    {C₀ C₁ W : Set E} (hC₀ : IsPLSphere 1 C₀) (hC₁ : IsPLSphere 1 C₁)
    {ρ : ℝ × ℝ → E} (hρ : IsPLHomeomorphOn ρ Rect W)
    (h₀ : ∀ s ∈ J, ρ (0, s) ∈ C₀) (h₁ : ∀ s ∈ J, ρ (1, s) ∈ C₁) :
    ∃ b t : ℝ → E,
      IsPLHomeomorphOn b I (closure (C₀ \ endArc ρ 0)) ∧
      IsPLHomeomorphOn t I (closure (C₁ \ endArc ρ 1)) ∧
      b 0 = ρ (0, -1) ∧ b 1 = ρ (0, 1) ∧
      t 0 = ρ (1, 1) ∧ t 1 = ρ (1, -1) := by
  obtain ⟨b, hb, hb0, hb1, -, -⟩ :=
    CircleComplementaryParameter.exists_complementary_parameter hC₀
      (by norm_num : (-1 : ℝ) < 1) (end_parameter hρ (c := 0) (by norm_num))
      (by rintro x ⟨s, hs, rfl⟩; exact h₀ s hs)
  obtain ⟨u, hu, hu0, hu1, -, -⟩ :=
    CircleComplementaryParameter.exists_complementary_parameter hC₁
      (by norm_num : (-1 : ℝ) < 1) (end_parameter hρ (c := 1) (by norm_num))
      (by rintro x ⟨s, hs, rfl⟩; exact h₁ s hs)
  refine ⟨b, fun s => u (1 - s), hb,
    CircleComplementaryParameter.reverse_parameter hu, hb0, hb1, ?_, ?_⟩
  · simpa only [sub_zero] using hu1
  · simpa only [sub_self] using hu0

/-- The finite complement and its PL disk structure are produced
internally.  Its four boundary parameters are all prescribed and
preserved, including the two sides of the original actual strip. -/
theorem exists_square_preserving_end_parameters
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hKc : IsConnected K.space)
    (hχK : eulerChar K = 0) {C₀ C₁ W : Set E}
    (hC₀ : IsPLSphere 1 C₀) (hC₁ : IsPLSphere 1 C₁) (hCdis : Disjoint C₀ C₁)
    (hKbd : (boundaryComplex 2 K).space = C₀ ∪ C₁)
    {ρ : ℝ × ℝ → E} (hρ : IsPLHomeomorphOn ρ Rect W) (hWK : W ⊆ K.space)
    (hproper : ∀ p ∈ Rect, ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1)
    (h₀ : ∀ s ∈ J, ρ (0, s) ∈ C₀) (h₁ : ∀ s ∈ J, ρ (1, s) ∈ C₁)
    {b t : ℝ → E}
    (hb : IsPLHomeomorphOn b I (closure (C₀ \ endArc ρ 0)))
    (ht : IsPLHomeomorphOn t I (closure (C₁ \ endArc ρ 1)))
    (hb0 : b 0 = ρ (0, -1)) (hb1 : b 1 = ρ (0, 1))
    (ht0 : t 0 = ρ (1, 1)) (ht1 : t 1 = ρ (1, -1)) :
    ∃ G : ℝ × ℝ → E,
      IsPLHomeomorphOn G spliceSquare (closure (K.space \ W)) ∧
      (∀ u ∈ I, G (-1, 2 * u - 1) = ρ (u, -1)) ∧
      (∀ u ∈ I, G (2 * u - 1, -1) = b u) ∧
      (∀ u ∈ I, G (1, 2 * u - 1) = ρ (u, 1)) ∧
      ∀ u ∈ I, G (1 - 2 * u, 1) = t u := by
  classical
  have hI0 : (0 : ℝ) ∈ I := by norm_num
  have hI1 : (1 : ℝ) ∈ I := by norm_num
  have hJm : (-1 : ℝ) ∈ J := by norm_num
  have hJp : (1 : ℝ) ∈ J := by norm_num
  have hB₀C : closure (C₀ \ endArc ρ 0) ⊆ C₀ :=
    closure_minimal sdiff_subset hC₀.isPolyhedron.isClosed
  have hB₁C : closure (C₁ \ endArc ρ 1) ⊆ C₁ :=
    closure_minimal sdiff_subset hC₁.isPolyhedron.isClosed
  have hsC₀ (s : ℝ) (hs : s ∈ J) : sideArc ρ s ∩ C₀ = {ρ (0, s)} := by
    apply Subset.antisymm
    · rintro x ⟨⟨u, hu, rfl⟩, hx⟩
      rcases (hproper (u, s) ⟨hu, hs⟩).mp (hKbd.symm.subset (Or.inl hx)) with h | h
      · have hu0 : u = 0 := h
        subst u
        rfl
      · have hu1 : u = 1 := h
        subst u
        exact (disjoint_left.mp hCdis hx (h₁ s hs)).elim
    · rintro x rfl
      exact ⟨⟨0, hI0, rfl⟩, h₀ s hs⟩
  have hsC₁ (s : ℝ) (hs : s ∈ J) : sideArc ρ s ∩ C₁ = {ρ (1, s)} := by
    apply Subset.antisymm
    · rintro x ⟨⟨u, hu, rfl⟩, hx⟩
      rcases (hproper (u, s) ⟨hu, hs⟩).mp (hKbd.symm.subset (Or.inr hx)) with h | h
      · have hu0 : u = 0 := h
        subst u
        exact (disjoint_left.mp hCdis (h₀ s hs) hx).elim
      · have hu1 : u = 1 := h
        subst u
        rfl
    · rintro x rfl
      exact ⟨⟨1, hI1, rfl⟩, h₁ s hs⟩
  have hLB : sideArc ρ (-1) ∩ closure (C₀ \ endArc ρ 0) = {ρ (0, -1)} := by
    apply Subset.antisymm
    · intro x hx
      exact (hsC₀ (-1) hJm).subset ⟨hx.1, hB₀C hx.2⟩
    · rintro x rfl
      exact ⟨⟨0, hI0, rfl⟩, hb0 ▸ hb.bijOn.mapsTo hI0⟩
  have hLT : sideArc ρ (-1) ∩ closure (C₁ \ endArc ρ 1) = {ρ (1, -1)} := by
    apply Subset.antisymm
    · intro x hx
      exact (hsC₁ (-1) hJm).subset ⟨hx.1, hB₁C hx.2⟩
    · rintro x rfl
      exact ⟨⟨1, hI1, rfl⟩, ht1 ▸ ht.bijOn.mapsTo hI1⟩
  have hBR : closure (C₀ \ endArc ρ 0) ∩ sideArc ρ 1 = {b 1} := by
    apply Subset.antisymm
    · intro x hx
      have he : x = ρ (0, 1) := (hsC₀ 1 hJp).subset ⟨hx.2, hB₀C hx.1⟩
      exact he.trans hb1.symm
    · rintro x rfl
      exact ⟨hb.bijOn.mapsTo hI1, ⟨0, hI0, hb1.symm⟩⟩
  have hRT : sideArc ρ 1 ∩ closure (C₁ \ endArc ρ 1) = {ρ (1, 1)} := by
    apply Subset.antisymm
    · intro x hx
      exact (hsC₁ 1 hJp).subset ⟨hx.1, hB₁C hx.2⟩
    · rintro x rfl
      exact ⟨⟨1, hI1, rfl⟩, ht0 ▸ ht.bijOn.mapsTo hI0⟩
  have hLR : Disjoint (sideArc ρ (-1)) (sideArc ρ 1) := by
    apply disjoint_left.mpr
    rintro x ⟨u, hu, hux⟩ ⟨v, hv, hvx⟩
    have he := congrArg Prod.snd
      (hρ.bijOn.injOn ⟨hu, hJm⟩ ⟨hv, hJp⟩ (hux.trans hvx.symm))
    norm_num at he
  have hBT : Disjoint (closure (C₀ \ endArc ρ 0)) (closure (C₁ \ endArc ρ 1)) :=
    hCdis.mono hB₀C hB₁C
  obtain ⟨R, hRfin, hR, hRspace, -, -, -, hRbd⟩ :=
    exists_actual_disk_complement K hK hKc hχK hC₀ hC₁ hCdis hKbd hρ hWK hproper h₀ h₁
  letI : Finite R.faces := hRfin.to_subtype
  obtain ⟨r, hr⟩ := hR
  have hboundary : r '' stdSimplexBoundary 2 =
      sideArc ρ (-1) ∪
        ((closure (C₀ \ endArc ρ 0) ∪ sideArc ρ 1) ∪ closure (C₁ \ endArc ρ 1)) := by
    rw [hr.image_stdSimplexBoundary_eq_boundaryComplex R rfl, hRbd]
    ext x
    simp only [mem_union]
    tauto
  obtain ⟨G, hG, hGl, hGb, hGr, hGt⟩ :=
    MarkedQuadrilateral.exists_square_preserving_four_arcs hr
      (side_parameter hρ hJm) hb (side_parameter hρ hJp) ht
      hb0 hb1 ht0.symm ht1 hLB hLR hLT hBR hBT hRT hboundary
  exact ⟨G, hRspace ▸ hG, hGl, hGb, hGr, hGt⟩

/-- Actual annulus coordinates supply the finite-manifold, boundary,
connectedness and Euler data.  Only the shared end-arc parameters
remain explicit, so several adjacent faces can use the same maps. -/
theorem exists_for_actual_annulus
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ I) K.space)
    {W : Set E} {ρ : ℝ × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ Rect W) (hWK : W ⊆ K.space)
    (hproper : ∀ p ∈ Rect, ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1)
    (h₀ : ∀ s ∈ J, ρ (0, s) ∈ φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}))
    (h₁ : ∀ s ∈ J, ρ (1, s) ∈ φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}))
    {b t : ℝ → E}
    (hb : IsPLHomeomorphOn b I
      (closure ((φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) \ endArc ρ 0)))
    (ht : IsPLHomeomorphOn t I
      (closure ((φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})) \ endArc ρ 1)))
    (hb0 : b 0 = ρ (0, -1)) (hb1 : b 1 = ρ (0, 1))
    (ht0 : t 0 = ρ (1, 1)) (ht1 : t 1 = ρ (1, -1)) :
    ∃ G : ℝ × ℝ → E,
      IsPLHomeomorphOn G spliceSquare (closure (K.space \ W)) ∧
      (∀ u ∈ I, G (-1, 2 * u - 1) = ρ (u, -1)) ∧
      (∀ u ∈ I, G (2 * u - 1, -1) = b u) ∧
      (∀ u ∈ I, G (1, 2 * u - 1) = ρ (u, 1)) ∧
      ∀ u ∈ I, G (1 - 2 * u, 1) = t u := by
  classical
  have hCircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  obtain ⟨hK, hKbd⟩ :=
    PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hφ
  have hC (c : ℝ) (hc : c ∈ I) :
      IsPLSphere 1 (φ '' (stdSimplexBoundary 2 ×ˢ {c})) := by
    have hsub : stdSimplexBoundary 2 ×ˢ {c} ⊆ stdSimplexBoundary 2 ×ˢ I := by
      intro p hp
      exact ⟨hp.1, (show p.2 = c from hp.2).symm ▸ hc⟩
    exact hCircle.of_isPLHomeomorphOn
      ((hCircle.isPolyhedron.isPLHomeomorphOn_prod_const c).trans
        (hφ.restrict (hCircle.isPolyhedron.prod (isHPolytope_singleton c).isPolyhedron) hsub))
  have hCdis : Disjoint (φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}))
      (φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
    have hpI : p ∈ stdSimplexBoundary 2 ×ˢ I :=
      ⟨hp.1, (show p.2 = 0 from hp.2).symm ▸ (by norm_num)⟩
    have hqI : q ∈ stdSimplexBoundary 2 ×ˢ I :=
      ⟨hq.1, (show q.2 = 1 from hq.2).symm ▸ (by norm_num)⟩
    have he := congrArg Prod.snd (hφ.bijOn.injOn hpI hqI (hpx.trans hqx.symm))
    have hp0 : p.2 = 0 := hp.2
    have hq1 : q.2 = 1 := hq.2
    rw [hp0, hq1] at he
    norm_num at he
  have hbd : (boundaryComplex 2 K).space =
      (φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) ∪
        (φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})) := by
    rw [hKbd, ← image_union, ← prod_union, singleton_union]
  have hKc : IsConnected K.space := by
    rw [← hφ.image_eq]
    exact (hCircle.isConnected.prod (isConnected_Icc zero_le_one)).image _
      hφ.isPiecewiseAffineOn.continuousOn
  let L := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite L.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hL : IsPLSphere 1 L.space := isPLSphere_simplexBoundary_std 1
  have hLspace : L.space = stdSimplexBoundary 2 := simplexBoundary_stdVertices_space 1
  have hφ' : IsPLHomeomorphOn φ (L.space ×ˢ I) K.space := by
    rw [hLspace]
    exact hφ
  have hχ : eulerChar K = 0 :=
    eulerChar_eq_zero_of_isPLHomeomorphOn_prod_Icc L K hL zero_le_one hφ'
  exact exists_square_preserving_end_parameters K hK hKc hχ (hC 0 (by norm_num))
    (hC 1 (by norm_num)) hCdis hbd hρ hWK hproper h₀ h₁ hb ht hb0 hb1 ht0 ht1

end RauzyN4.AnnularStripRectangle

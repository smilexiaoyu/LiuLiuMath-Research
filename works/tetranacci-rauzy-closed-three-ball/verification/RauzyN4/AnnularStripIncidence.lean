import RauzyN4.AnnularStripRectangle

/-!
Literal incidences of an annulus after removal of an actual proper
strip.  Each old boundary circle meets the closed complement in
exactly its complementary arc.  These equalities supply the actual
common edges when adjacent complementary faces are glued.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.AnnularStripComplement

namespace RauzyN4.AnnularStripIncidence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J

def level (φ : (Fin 3 → ℝ) × ℝ → E) (c : ℝ) : Set E := φ '' (Circle ×ˢ {c})

/-- The two actual original boundary traces of the literal closed
complement.  No boundary-incidence equality is a caller input. -/
theorem complement_boundary_traces
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (Circle ×ˢ I) K.space)
    {W : Set E} {ρ : ℝ × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ Rect W) (hWK : W ⊆ K.space)
    (hproper : ∀ p ∈ Rect, ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1)
    (h₀ : ∀ s ∈ J, ρ (0, s) ∈ level φ 0)
    (h₁ : ∀ s ∈ J, ρ (1, s) ∈ level φ 1) :
    closure (K.space \ W) ∩ level φ 0 = closure (level φ 0 \ endArc ρ 0) ∧
    closure (K.space \ W) ∩ level φ 1 = closure (level φ 1 \ endArc ρ 1) := by
  classical
  have hI0 : (0 : ℝ) ∈ I := by norm_num
  have hI1 : (1 : ℝ) ∈ I := by norm_num
  have hJm : (-1 : ℝ) ∈ J := by norm_num
  have hJp : (1 : ℝ) ∈ J := by norm_num
  have hCircle : IsPLSphere 1 Circle := by
    change IsPLSphere 1 (stdSimplexBoundary 2)
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  have hC (c : ℝ) (hc : c ∈ I) : IsPLSphere 1 (level φ c) := by
    have hsub : Circle ×ˢ {c} ⊆ Circle ×ˢ I := by
      intro p hp
      exact ⟨hp.1, (show p.2 = c from hp.2).symm ▸ hc⟩
    exact hCircle.of_isPLHomeomorphOn
      ((hCircle.isPolyhedron.isPLHomeomorphOn_prod_const c).trans
        (hφ.restrict (hCircle.isPolyhedron.prod (isHPolytope_singleton c).isPolyhedron) hsub))
  have hCdis : Disjoint (level φ 0) (level φ 1) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
    have hpI : p ∈ Circle ×ˢ I :=
      ⟨hp.1, (show p.2 = 0 from hp.2).symm ▸ hI0⟩
    have hqI : q ∈ Circle ×ˢ I :=
      ⟨hq.1, (show q.2 = 1 from hq.2).symm ▸ hI1⟩
    have he := congrArg Prod.snd (hφ.bijOn.injOn hpI hqI (hpx.trans hqx.symm))
    have hp0 : p.2 = 0 := hp.2
    have hq1 : q.2 = 1 := hq.2
    rw [hp0, hq1] at he
    norm_num at he
  obtain ⟨hK, hKbd⟩ :=
    PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hφ
  have hbd : (boundaryComplex 2 K).space = level φ 0 ∪ level φ 1 := by
    change _ = φ '' (Circle ×ˢ {(0 : ℝ)}) ∪ φ '' (Circle ×ˢ {(1 : ℝ)})
    rw [hKbd, ← image_union, ← prod_union, singleton_union]
  obtain ⟨b, t, hb, ht, hb0, hb1, ht0, ht1⟩ :=
    AnnularStripRectangle.exists_end_complement_parameters (hC 0 hI0) (hC 1 hI1) hρ h₀ h₁
  have hB₀C : closure (level φ 0 \ endArc ρ 0) ⊆ level φ 0 :=
    closure_minimal sdiff_subset (hC 0 hI0).isPolyhedron.isClosed
  have hB₁C : closure (level φ 1 \ endArc ρ 1) ⊆ level φ 1 :=
    closure_minimal sdiff_subset (hC 1 hI1).isPolyhedron.isClosed
  have hs0 (s : ℝ) (hs : s ∈ J) {x : E}
      (hx : x ∈ sideArc ρ s ∩ level φ 0) : x = ρ (0, s) := by
    obtain ⟨u, hu, hux⟩ := hx.1
    change ρ (u, s) = x at hux
    have hxc : ρ (u, s) ∈ level φ 0 := hux.symm ▸ hx.2
    rcases (hproper (u, s) ⟨hu, hs⟩).mp (hbd.symm.subset (Or.inl hxc)) with h | h
    · have hu0 : u = 0 := h
      subst u
      exact hux.symm
    · have hu1 : u = 1 := h
      subst u
      exact (disjoint_left.mp hCdis hxc (h₁ s hs)).elim
  have hs1 (s : ℝ) (hs : s ∈ J) {x : E}
      (hx : x ∈ sideArc ρ s ∩ level φ 1) : x = ρ (1, s) := by
    obtain ⟨u, hu, hux⟩ := hx.1
    change ρ (u, s) = x at hux
    have hxc : ρ (u, s) ∈ level φ 1 := hux.symm ▸ hx.2
    rcases (hproper (u, s) ⟨hu, hs⟩).mp (hbd.symm.subset (Or.inr hxc)) with h | h
    · have hu0 : u = 0 := h
      subst u
      exact (disjoint_left.mp hCdis (h₀ s hs) hxc).elim
    · have hu1 : u = 1 := h
      subst u
      exact hux.symm
  obtain ⟨R, hRfin, hR, hRsp, hRK, -, -, hRbd⟩ :=
    AnnularStripComplement.exists_for_actual_annulus K hφ hρ hWK hproper h₀ h₁
  letI : Finite R.faces := hRfin.to_subtype
  have hRt0 : R.space ∩ level φ 0 = closure (level φ 0 \ endArc ρ 0) := by
    apply Subset.antisymm
    · rintro x ⟨hxR, hxC⟩
      have hxBd : x ∈ (boundaryComplex 2 R).space :=
        inter_boundaryComplex_space_subset_of_subset K R hK
          hR.isCombinatorialManifoldWithBoundary hRK ⟨hxR, hbd.symm.subset (Or.inl hxC)⟩
      rcases hRbd.subset hxBd with (hx0 | hx1) | (hxm | hxp)
      · exact hx0
      · exact (disjoint_left.mp hCdis hxC (hB₁C hx1)).elim
      · rw [hs0 (-1) hJm ⟨hxm, hxC⟩]
        exact hb0 ▸ hb.bijOn.mapsTo hI0
      · rw [hs0 1 hJp ⟨hxp, hxC⟩]
        exact hb1 ▸ hb.bijOn.mapsTo hI1
    · intro x hx
      exact ⟨boundaryComplex_space_subset 2 R (hRbd.symm.subset (Or.inl (Or.inl hx))), hB₀C hx⟩
  have hRt1 : R.space ∩ level φ 1 = closure (level φ 1 \ endArc ρ 1) := by
    apply Subset.antisymm
    · rintro x ⟨hxR, hxC⟩
      have hxBd : x ∈ (boundaryComplex 2 R).space :=
        inter_boundaryComplex_space_subset_of_subset K R hK
          hR.isCombinatorialManifoldWithBoundary hRK ⟨hxR, hbd.symm.subset (Or.inr hxC)⟩
      rcases hRbd.subset hxBd with (hx0 | hx1) | (hxm | hxp)
      · exact (disjoint_left.mp hCdis (hB₀C hx0) hxC).elim
      · exact hx1
      · rw [hs1 (-1) hJm ⟨hxm, hxC⟩]
        exact ht1 ▸ ht.bijOn.mapsTo hI1
      · rw [hs1 1 hJp ⟨hxp, hxC⟩]
        exact ht0 ▸ ht.bijOn.mapsTo hI0
    · intro x hx
      exact ⟨boundaryComplex_space_subset 2 R (hRbd.symm.subset (Or.inl (Or.inr hx))), hB₁C hx⟩
  rw [hRsp] at hRt0 hRt1
  exact ⟨hRt0, hRt1⟩

/-- Literal closed complements distribute across an actual two-piece
cover when the removed set has the two stated actual traces. -/
theorem closure_complement_union {X Y W A B : Set E}
    (hXA : X ∩ W = A) (hYB : Y ∩ W = B) :
    closure ((X ∪ Y) \ W) = closure (X \ A) ∪ closure (Y \ B) := by
  have hX : X \ W = X \ A := by
    rw [← hXA]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hY : Y \ W = Y \ B := by
    rw [← hYB]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [union_sdiff_distrib, closure_union, hX, hY]

/-- The exact common edge of two actual complementary faces is
inherited from their original face intersection and old traces. -/
theorem intersection_of_common_trace {X Y P Q C L : Set E}
    (hPX : P ⊆ X) (hQY : Q ⊆ Y) (hXY : X ∩ Y = C)
    (hPC : P ∩ C = L) (hQC : Q ∩ C = L) : P ∩ Q = L := by
  apply Subset.antisymm
  · rintro x ⟨hxP, hxQ⟩
    exact hPC.subset ⟨hxP, hXY.subset ⟨hPX hxP, hQY hxQ⟩⟩
  · intro x hx
    exact ⟨(hPC.symm.subset hx).1, (hQC.symm.subset hx).1⟩

/-- The two-common-edge version is used for the two large rectangles
forming the whole complementary side wall. -/
theorem intersection_of_two_common_traces {X Y P Q C₀ C₁ L₀ L₁ : Set E}
    (hPX : P ⊆ X) (hQY : Q ⊆ Y) (hXY : X ∩ Y = C₀ ∪ C₁)
    (hP0 : P ∩ C₀ = L₀) (hP1 : P ∩ C₁ = L₁)
    (hQ0 : Q ∩ C₀ = L₀) (hQ1 : Q ∩ C₁ = L₁) : P ∩ Q = L₀ ∪ L₁ := by
  apply intersection_of_common_trace hPX hQY hXY
  · rw [inter_union_distrib_left, hP0, hP1]
  · rw [inter_union_distrib_left, hQ0, hQ1]

end RauzyN4.AnnularStripIncidence

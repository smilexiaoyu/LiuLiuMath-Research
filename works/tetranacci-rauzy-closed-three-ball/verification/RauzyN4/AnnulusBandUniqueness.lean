import RauzyN4.PinnedLoopCompatible

/-!
Literal region uniqueness inside an actual finite PL annulus.
Once the two boundary circles of a connected finite subsurface have
been placed at two distinct levels, the subsurface is exactly the
closed band between those levels.  This pays the carrier equality
needed when identifying the actual cut seam.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusBandUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

/-- A connected subset cannot cross the actual intrinsic boundary of
a full-dimensional finite PL submanifold without meeting it. -/
theorem subset_of_preconnected_of_meets_of_disjoint_boundary
    {n : ℕ} (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K)
    (hA : IsCombinatorialManifoldWithBoundary (n + 1) A)
    (hAK : A.space ⊆ K.space)
    (hAbd : Disjoint A.space (boundaryComplex (n + 1) K).space)
    {V : Set E} (hVK : V ⊆ K.space) (hV : IsPreconnected V)
    (hmeet : (V ∩ A.space).Nonempty)
    (hdis : Disjoint V (boundaryComplex (n + 1) A).space) : V ⊆ A.space := by
  let S : Set K.space := ((↑) : K.space → E) ⁻¹' A.space
  let T : Set K.space := ((↑) : K.space → E) ⁻¹' V
  have hS : IsClosed S := (isPolyhedron_space A).isClosed.preimage continuous_subtype_val
  have hT : IsPreconnected T := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hVK]
    exact hV
  have hfront : frontier S =
      ((↑) : K.space → E) ⁻¹' (boundaryComplex (n + 1) A).space :=
    frontier_preimage_space_eq_preimage_boundaryComplex K A hK hA hAK hAbd
  intro x hx
  by_contra hxA
  obtain ⟨y, hyV, hyA⟩ := hmeet
  have hcover : T ⊆ S ∪ closure Sᶜ := by
    intro z _
    by_cases hz : z ∈ S
    · exact Or.inl hz
    · exact Or.inr (subset_closure hz)
  obtain ⟨z, hzT, hzS, hzC⟩ := isPreconnected_closed_iff.mp hT S (closure Sᶜ)
    hS isClosed_closure hcover ⟨⟨y, hVK hyV⟩, hyV, hyA⟩
      ⟨⟨x, hVK hx⟩, hx, subset_closure hxA⟩
  have hzf : z ∈ frontier S := by
    rw [frontier_eq_closure_inter_closure, hS.closure_eq]
    exact ⟨hzS, hzC⟩
  rw [hfront] at hzf
  exact disjoint_left.mp hdis hzT hzf

/-- The original finite subsurface, with its actual boundary, is the
literal closed band in the supplied actual annulus coordinates.  No
homeomorphism of the subsurface or region-equality input is assumed. -/
theorem space_eq_band_of_boundary_levels
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hA : IsCombinatorialManifoldWithBoundary 2 A)
    (hAc : IsConnected A.space) (hAK : A.space ⊆ K.space)
    (hAbd : Disjoint A.space (boundaryComplex 2 K).space)
    {g : (Fin 3 → ℝ) × ℝ → E}
    (hg : IsPLHomeomorphOn g Cylinder K.space)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hbd : (boundaryComplex 2 A).space =
      g '' (Circle ×ˢ {a}) ∪ g '' (Circle ×ˢ {b})) :
    A.space = g '' (Circle ×ˢ Icc a b) := by
  let J := g '' (Circle ×ˢ {a})
  let L := g '' (Circle ×ˢ {b})
  let F := g '' (Circle ×ˢ Icc a b)
  let D₀ := g '' (Circle ×ˢ Icc (0 : ℝ) a)
  let D₁ := g '' (Circle ×ˢ Icc b (1 : ℝ))
  let O := A.space \ (boundaryComplex 2 A).space
  let V := g '' (Circle ×ˢ Ioo a b)
  have hsubF : Circle ×ˢ Icc a b ⊆ Cylinder := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact ⟨hz, ha.le.trans ht.1, ht.2.trans hb.le⟩
  have hsub₀ : Circle ×ˢ Icc (0 : ℝ) a ⊆ Cylinder := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact ⟨hz, ht.1, ht.2.trans (hab.trans hb).le⟩
  have hsub₁ : Circle ×ˢ Icc b (1 : ℝ) ⊆ Cylinder := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact ⟨hz, (ha.trans hab).le.trans ht.1, ht.2⟩
  have hsubV : Circle ×ˢ Ioo a b ⊆ Cylinder :=
    (prod_mono subset_rfl Ioo_subset_Icc_self).trans hsubF
  have hsubJ : Circle ×ˢ {a} ⊆ Cylinder := by
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact ⟨hz, ha.le, (hab.trans hb).le⟩
  have hsubL : Circle ×ˢ {b} ⊆ Cylinder := by
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact ⟨hz, (ha.trans hab).le, hb.le⟩
  have hFc : IsClosed F :=
    ((circle_isPLSphere.isPolyhedron.isCompact.prod isCompact_Icc).image_of_continuousOn
      (hg.isPiecewiseAffineOn.continuousOn.mono hsubF)).isClosed
  have hD₀c : IsClosed D₀ :=
    ((circle_isPLSphere.isPolyhedron.isCompact.prod isCompact_Icc).image_of_continuousOn
      (hg.isPiecewiseAffineOn.continuousOn.mono hsub₀)).isClosed
  have hD₁c : IsClosed D₁ :=
    ((circle_isPLSphere.isPolyhedron.isCompact.prod isCompact_Icc).image_of_continuousOn
      (hg.isPiecewiseAffineOn.continuousOn.mono hsub₁)).isClosed
  have hDdis : Disjoint D₀ D₁ := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have hpq := hg.bijOn.injOn (hsub₀ hp) (hsub₁ hq) hqp.symm
    have heq := congrArg Prod.snd hpq
    linarith [hp.2.2, hq.2.1]
  have hcover : K.space ⊆ D₀ ∪ D₁ ∪ F := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hg.bijOn.surjOn hx
    by_cases hpa : p.2 ≤ a
    · exact Or.inl (Or.inl ⟨p, ⟨hp.1, hp.2.1, hpa⟩, rfl⟩)
    · by_cases hpb : b ≤ p.2
      · exact Or.inl (Or.inr ⟨p, ⟨hp.1, hpb, hp.2.2⟩, rfl⟩)
      · exact Or.inr ⟨p, ⟨hp.1, (lt_of_not_ge hpa).le, (lt_of_not_ge hpb).le⟩, rfl⟩
  have hcap₀ : F ∩ D₀ = J := by
    apply Subset.antisymm
    · rintro x ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
      have heq := congrArg Prod.snd (hg.bijOn.injOn (hsubF hp) (hsub₀ hq) hqp.symm)
      have hpa : p.2 = a := by linarith [hp.2.1, hq.2.2]
      exact ⟨p, ⟨hp.1, hpa⟩, rfl⟩
    · rintro x ⟨p, hp, rfl⟩
      have hpF : p ∈ Circle ×ˢ Icc a b := ⟨hp.1, hp.2.symm ▸ ⟨le_rfl, hab.le⟩⟩
      have hpD : p ∈ Circle ×ˢ Icc (0 : ℝ) a := ⟨hp.1, hp.2.symm ▸ ⟨ha.le, le_rfl⟩⟩
      exact ⟨mem_image_of_mem g hpF, mem_image_of_mem g hpD⟩
  have hcap₁ : F ∩ D₁ = L := by
    apply Subset.antisymm
    · rintro x ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
      have heq := congrArg Prod.snd (hg.bijOn.injOn (hsubF hp) (hsub₁ hq) hqp.symm)
      have hpb : p.2 = b := by linarith [hp.2.2, hq.2.1]
      exact ⟨p, ⟨hp.1, hpb⟩, rfl⟩
    · rintro x ⟨p, hp, rfl⟩
      have hpF : p ∈ Circle ×ˢ Icc a b := ⟨hp.1, hp.2.symm ▸ ⟨hab.le, le_rfl⟩⟩
      have hpD : p ∈ Circle ×ˢ Icc b (1 : ℝ) := ⟨hp.1, hp.2.symm ▸ ⟨le_rfl, hb.le⟩⟩
      exact ⟨mem_image_of_mem g hpF, mem_image_of_mem g hpD⟩
  have hJA : J ⊆ A.space :=
    fun _ hx => boundaryComplex_space_subset 2 A (hbd.symm.subset (Or.inl hx))
  have hLA : L ⊆ A.space :=
    fun _ hx => boundaryComplex_space_subset 2 A (hbd.symm.subset (Or.inr hx))
  obtain ⟨z, hz⟩ := circle_isPLSphere.isConnected.nonempty
  have hJne : J.Nonempty := ⟨g (z, a), (z, a), ⟨hz, rfl⟩, rfl⟩
  have hLne : L.Nonempty := ⟨g (z, b), (z, b), ⟨hz, rfl⟩, rfl⟩
  have hOc : IsConnected O := hA.isConnected_sdiff_boundaryComplex_space hAc
  have hclO : closure O = A.space :=
    Subset.antisymm (closure_minimal sdiff_subset (isPolyhedron_space A).isClosed)
      hA.space_subset_closure_sdiff_boundaryComplex_space
  have hOF : O ⊆ F := by
    have hside₀ : O ⊆ D₁ ∪ F := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hOc.isPreconnected D₀ (D₁ ∪ F)
        hD₀c (hD₁c.union hFc) (by
          intro x hx
          rcases hcover (hAK hx.1) with (h0 | h1) | hF
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr hF)) (by
          apply disjoint_iff_inter_eq_empty.mp
          apply disjoint_left.mpr
          intro x hx hxcap
          rcases hxcap.2 with h1 | hF
          · exact disjoint_left.mp hDdis hxcap.1 h1
          · exact hx.2 (hbd.symm.subset (Or.inl (hcap₀.subset ⟨hF, hxcap.1⟩)))) with h | h
      · have hsubA : A.space ⊆ D₀ := hclO ▸ closure_minimal h hD₀c
        obtain ⟨x, hx⟩ := hLne
        exact False.elim (disjoint_left.mp hDdis (hsubA (hLA hx)) (hcap₁.symm.subset hx).2)
      · exact h
    have hside₁ : O ⊆ D₀ ∪ F := by
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hOc.isPreconnected D₁ (D₀ ∪ F)
        hD₁c (hD₀c.union hFc) (by
          intro x hx
          rcases hcover (hAK hx.1) with (h0 | h1) | hF
          · exact Or.inr (Or.inl h0)
          · exact Or.inl h1
          · exact Or.inr (Or.inr hF)) (by
          apply disjoint_iff_inter_eq_empty.mp
          apply disjoint_left.mpr
          intro x hx hxcap
          rcases hxcap.2 with h0 | hF
          · exact disjoint_left.mp hDdis h0 hxcap.1
          · exact hx.2 (hbd.symm.subset (Or.inr (hcap₁.subset ⟨hF, hxcap.1⟩)))) with h | h
      · have hsubA : A.space ⊆ D₁ := hclO ▸ closure_minimal h hD₁c
        obtain ⟨x, hx⟩ := hJne
        exact False.elim (disjoint_left.mp hDdis (hcap₀.symm.subset hx).2 (hsubA (hJA hx)))
      · exact h
    intro x hx
    rcases hside₀ hx with h1 | hF
    · rcases hside₁ hx with h0 | hF
      · exact False.elim (disjoint_left.mp hDdis h0 h1)
      · exact hF
    · exact hF
  have hAF : A.space ⊆ F := hclO ▸ closure_minimal hOF hFc
  have hVeq : V = F \ (J ∪ L) := by
    apply Subset.antisymm
    · rintro x ⟨p, hp, rfl⟩
      refine ⟨mem_image_of_mem g ⟨hp.1, hp.2.1.le, hp.2.2.le⟩, ?_⟩
      rintro (⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩)
      · have heq := congrArg Prod.snd (hg.bijOn.injOn (hsubV hp) (hsubJ hq) hqp.symm)
        exact hp.2.1.ne' (heq.trans hq.2)
      · have heq := congrArg Prod.snd (hg.bijOn.injOn (hsubV hp) (hsubL hq) hqp.symm)
        exact hp.2.2.ne (heq.trans hq.2)
    · rintro x ⟨⟨p, hp, rfl⟩, hn⟩
      have hpa : p.2 ≠ a := fun heq => hn (Or.inl ⟨p, ⟨hp.1, heq⟩, rfl⟩)
      have hpb : p.2 ≠ b := fun heq => hn (Or.inr ⟨p, ⟨hp.1, heq⟩, rfl⟩)
      exact ⟨p, ⟨hp.1, lt_of_le_of_ne hp.2.1 hpa.symm, lt_of_le_of_ne hp.2.2 hpb⟩, rfl⟩
  have hVc : IsConnected V :=
    (circle_isPLSphere.isConnected.prod (isConnected_Ioo hab)).image g
      (hg.isPiecewiseAffineOn.continuousOn.mono hsubV)
  have hclV : closure V = F := by
    have hdomain : closure (Circle ×ˢ Ioo a b) = Circle ×ˢ Icc a b := by
      rw [closure_prod_eq, circle_isPLSphere.isPolyhedron.isClosed.closure_eq, closure_Ioo hab.ne]
    apply Subset.antisymm (closure_minimal (fun _ hx => (hVeq.subset hx).1) hFc)
    have hcont : ContinuousOn g (closure (Circle ×ˢ Ioo a b)) := by
      rw [hdomain]
      exact hg.isPiecewiseAffineOn.continuousOn.mono hsubF
    have hdense := hcont.image_closure
    rw [hdomain] at hdense
    exact hdense
  have hVK : V ⊆ K.space := by
    rintro x ⟨p, hp, rfl⟩
    exact hg.bijOn.mapsTo (hsubV hp)
  have hmeet : (V ∩ A.space).Nonempty := by
    obtain ⟨x, hx⟩ := hOc.nonempty
    refine ⟨x, hVeq.symm.subset ⟨hOF hx, ?_⟩, hx.1⟩
    exact fun he => hx.2 (hbd.symm.subset he)
  have hVdis : Disjoint V (boundaryComplex 2 A).space := by
    rw [hVeq, hbd]
    exact disjoint_sdiff_left
  have hVA := subset_of_preconnected_of_meets_of_disjoint_boundary K A hK hA hAK hAbd
    hVK hVc.isPreconnected hmeet hVdis
  have hFA : F ⊆ A.space := by
    rw [← hclV]
    exact closure_minimal hVA (isPolyhedron_space A).isClosed
  exact Subset.antisymm hAF hFA

end RauzyN4.AnnulusBandUniqueness

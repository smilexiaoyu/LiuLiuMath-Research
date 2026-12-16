import RauzyN4.PinnedLoopCompatible

/-!
Actual simultaneous PL level coordinates for finite disjoint essential
circles in an annulus, with the original late-end parametrization fixed
pointwise.  The core finite-circle straightening is the already proved
`exists_isPLHomeomorphOn_prism_lateral_levels` from PinnedLoopCompatible.

The transport argument follows the explicit source proof of
EssentialPolygonProductCoordinates (DifferentialGeometry contributors,
Apache 2.0); that vendor module is not imported.  The late-end correction
is constructed here from the two actual endpoint parametrizations.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusEssentialLevels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Transport the paid finite-family straightening to the same actual
annulus carrier.  No level-coordinate data are supplied as assumptions. -/
theorem exists_essential_levels
    {A : Set E} {h : (Fin 3 → ℝ) × ℝ → E}
    (hh : IsPLHomeomorphOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {C : Set (Set E)} (hC : C.Finite) (hCsph : ∀ c ∈ C, IsPLSphere 1 c)
    (hCA : ∀ c ∈ C, c ⊆ A \ (h '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {1})))
    (hCess : ∀ c ∈ C, ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = c)
    (hCdisj : C.PairwiseDisjoint id) :
    ∃ (g : (Fin 3 → ℝ) × ℝ → E) (s : Set E → ℝ),
      IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A ∧
      g '' (stdSimplexBoundary 2 ×ˢ {0}) = h '' (stdSimplexBoundary 2 ×ˢ {0}) ∧
      g '' (stdSimplexBoundary 2 ×ˢ {1}) = h '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
      ∀ c ∈ C, s c ∈ Ioo (0 : ℝ) 1 ∧ g '' (stdSimplexBoundary 2 ×ˢ {s c}) = c := by
  classical
  have hhi : IsPLHomeomorphOn (Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) A
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := hh.symm
  set k := Function.invFunOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) with hkdef
  have hcA : ∀ c ∈ C, c ⊆ A := fun c hc x hx => (hCA c hc hx).1
  have hhk : ∀ c ∈ C, h '' (k '' c) = c := fun c hc =>
    LeftInvOn.image_image (hh.bijOn.invOn_invFunOn.2.mono (hcA c hc))
  have hkC : ∀ c ∈ C, k '' c ⊆ stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1 := by
    rintro c hc _ ⟨x, hx, rfl⟩
    have hxA := hcA c hc hx
    have hyA := hhi.bijOn.mapsTo hxA
    have hhy : h (k x) = x := hh.bijOn.invOn_invFunOn.2 hxA
    refine ⟨hyA.1, lt_of_le_of_ne hyA.2.1 fun h0 => ?_,
      lt_of_le_of_ne hyA.2.2 fun h1 => ?_⟩
    · exact (hCA c hc hx).2 (Or.inl ⟨_, ⟨hyA.1, h0.symm⟩, hhy⟩)
    · exact (hCA c hc hx).2 (Or.inr ⟨_, ⟨hyA.1, h1⟩, hhy⟩)
  have hkS : ∀ c ∈ C, IsPLSphere 1 (k '' c) := fun c hc =>
    (hCsph c hc).of_isPLHomeomorphOn (hhi.restrict (hCsph c hc).isPolyhedron (hcA c hc))
  have hkE : ∀ c ∈ C,
      ¬ ∃ (D : Set ((Fin 3 → ℝ) × ℝ)) (r : (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
        D ⊆ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 ∧
        r '' stdSimplexBoundary 2 = k '' c := by
    rintro c hc ⟨D, r, hr, hDA, hrb⟩
    exact hCess c hc ⟨h '' D, h ∘ r,
      hr.trans (hh.restrict (IsPLBall.isPolyhedron ⟨r, hr⟩) hDA),
      image_subset_iff.mpr fun d hd => hh.bijOn.mapsTo (hDA hd),
      by rw [image_comp, hrb, hhk c hc]⟩
  have hC'disj : ((fun c => k '' c) '' C).PairwiseDisjoint id := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ hne
    have hcc : c ≠ c' := fun hcc => hne (congrArg (fun c => k '' c) hcc)
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    have e1 : h (k x') = x' := hh.bijOn.invOn_invFunOn.2 (hcA c' hc' hx')
    have e2 : h (k x) = x := hh.bijOn.invOn_invFunOn.2 (hcA c hc hx)
    have hx'x : x' = x := by rw [← e1, hxx', e2]
    exact disjoint_left.mp (hCdisj hc hc' hcc) hx (hx'x ▸ hx')
  obtain ⟨Φ, s, hΦ, hΦ0, hΦ1, hΦC⟩ := exists_isPLHomeomorphOn_prism_lateral_levels
    ((fun c => k '' c) '' C) (hC.image _)
    (by rintro _ ⟨c, hc, rfl⟩; exact hkS c hc)
    (by rintro _ ⟨c, hc, rfl⟩; exact hkC c hc)
    (by rintro _ ⟨c, hc, rfl⟩; exact hkE c hc) hC'disj
  refine ⟨h ∘ Φ, fun c => s (k '' c), hΦ.trans hh,
    by rw [image_comp, hΦ0], by rw [image_comp, hΦ1], fun c hc => ?_⟩
  obtain ⟨hs, hΦc⟩ := hΦC _ ⟨c, hc, rfl⟩
  exact ⟨hs, by rw [image_comp, hΦc, hhk c hc]⟩

/-- Reparametrize the circle factor of the actual PL annulus to restore
the given late-end map pointwise, without changing any level circle. -/
theorem exists_level_preserving_late_correction
    {A : Set E} {h g : (Fin 3 → ℝ) × ℝ → E}
    (hh : IsPLHomeomorphOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    (hg : IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    (hglate : g '' (stdSimplexBoundary 2 ×ˢ {1}) =
      h '' (stdSimplexBoundary 2 ×ˢ {1})) :
    ∃ k : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A ∧
      (∀ z ∈ stdSimplexBoundary 2, k (z, 1) = h (z, 1)) ∧
      ∀ t : ℝ, k '' (stdSimplexBoundary 2 ×ˢ {t}) =
        g '' (stdSimplexBoundary 2 ×ˢ {t}) := by
  classical
  let _ : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hBpoly : IsPolyhedron (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPolyhedron_space _
  have hsub : stdSimplexBoundary 2 ×ˢ ({1} : Set ℝ) ⊆
      stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    exact ⟨hz, by norm_num⟩
  have hg1 : IsPLHomeomorphOn (fun z => g (z, 1)) (stdSimplexBoundary 2)
      (h '' (stdSimplexBoundary 2 ×ˢ {1})) := by
    have hhg : IsPLHomeomorphOn (fun z : Fin 3 → ℝ => g (z, 1))
        (stdSimplexBoundary 2) (g '' (stdSimplexBoundary 2 ×ˢ {1})) :=
      (hBpoly.isPLHomeomorphOn_prod_const (1 : ℝ)).trans
      (hg.restrict (isPolyhedron_prod_singleton hBpoly (1 : ℝ)) hsub)
    rw [hglate] at hhg
    exact hhg
  have hh1 : IsPLHomeomorphOn (fun z => h (z, 1)) (stdSimplexBoundary 2)
      (h '' (stdSimplexBoundary 2 ×ˢ {1})) := by
    exact (hBpoly.isPLHomeomorphOn_prod_const (1 : ℝ)).trans
      (hh.restrict (isPolyhedron_prod_singleton hBpoly (1 : ℝ)) hsub)
  let μ : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    Function.invFunOn (fun z => g (z, 1)) (stdSimplexBoundary 2) ∘ fun z => h (z, 1)
  have hμ : IsPLHomeomorphOn μ (stdSimplexBoundary 2) (stdSimplexBoundary 2) :=
    hh1.trans hg1.symm
  have hμlate : ∀ z ∈ stdSimplexBoundary 2, g (μ z, 1) = h (z, 1) := by
    intro z hz
    exact hg1.bijOn.invOn_invFunOn.2 (hh1.bijOn.mapsTo hz)
  let k := g ∘ Prod.map μ id
  have hk : IsPLHomeomorphOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A :=
    (hμ.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hg
  refine ⟨k, hk, hμlate, fun t => ?_⟩
  change (g ∘ Prod.map μ id) '' (stdSimplexBoundary 2 ×ˢ {t}) = _
  rw [image_comp]
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
    exact ⟨hμ.bijOn.mapsTo hz, hu⟩
  · rintro ⟨z, u⟩ ⟨hz, hu⟩
    obtain ⟨w, hw, hmw⟩ := hμ.bijOn.surjOn hz
    exact ⟨(w, u), ⟨hw, hu⟩, Prod.ext hmw rfl⟩

/-- Produce all level coordinates while retaining the original late
parametrization exactly. -/
theorem exists_essential_levels_fix_late
    {A : Set E} {h : (Fin 3 → ℝ) × ℝ → E}
    (hh : IsPLHomeomorphOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {C : Set (Set E)} (hC : C.Finite) (hCsph : ∀ c ∈ C, IsPLSphere 1 c)
    (hCA : ∀ c ∈ C, c ⊆ A \ (h '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {1})))
    (hCess : ∀ c ∈ C, ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = c)
    (hCdisj : C.PairwiseDisjoint id) :
    ∃ (g : (Fin 3 → ℝ) × ℝ → E) (s : Set E → ℝ),
      IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A ∧
      g '' (stdSimplexBoundary 2 ×ˢ {0}) = h '' (stdSimplexBoundary 2 ×ˢ {0}) ∧
      (∀ z ∈ stdSimplexBoundary 2, g (z, 1) = h (z, 1)) ∧
      ∀ c ∈ C, s c ∈ Ioo (0 : ℝ) 1 ∧ g '' (stdSimplexBoundary 2 ×ˢ {s c}) = c := by
  obtain ⟨g, s, hg, hg0, hg1, hgC⟩ := exists_essential_levels hh hC hCsph hCA hCess hCdisj
  obtain ⟨k, hk, hklate, hklevel⟩ := exists_level_preserving_late_correction hh hg hg1
  exact ⟨k, s, hk, (hklevel 0).trans hg0, hklate,
    fun c hc => ⟨(hgC c hc).1, (hklevel (s c)).trans (hgC c hc).2⟩⟩

end RauzyN4.AnnulusEssentialLevels

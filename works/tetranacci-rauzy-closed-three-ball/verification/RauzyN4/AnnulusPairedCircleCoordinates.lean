import RauzyN4.AnnulusEssentialLevels

/-!
Produce the ordered coordinates and the actual gluing map of a paired
essential double circle.  Inputs are two actual disjoint PL source
circles, each mapping PL-homeomorphically to the same target circle.
Neither horizontal source coordinates nor a gluing homeomorphism are
assumed.  The source annulus and its late parametrization are retained.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusPairedCircleCoordinates

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private theorem stdCircle_polyhedron : IsPolyhedron (stdSimplexBoundary 2) := by
  let _ : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPolyhedron_space _

theorem level_restriction
    {A D : Set E} {J : Set F} {g : (Fin 3 → ℝ) × ℝ → E} {f : E → F}
    (hg : IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hlevel : g '' (stdSimplexBoundary 2 ×ˢ {t}) = D)
    (hf : IsPLHomeomorphOn f D J) :
    IsPLHomeomorphOn (fun z => f (g (z, t))) (stdSimplexBoundary 2) J := by
  have hsub : stdSimplexBoundary 2 ×ˢ ({t} : Set ℝ) ⊆
      stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨z, u⟩ ⟨hz, rfl⟩
    exact ⟨hz, ht⟩
  have hgr : IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ {t}) D := by
    have h := hg.restrict (isPolyhedron_prod_singleton stdCircle_polyhedron t) hsub
    rwa [hlevel] at h
  exact ((stdCircle_polyhedron.isPLHomeomorphOn_prod_const t).trans hgr).trans hf

theorem exists_actual_pairing
    {J : Set F} {u v : (Fin 3 → ℝ) → F}
    (hu : IsPLHomeomorphOn u (stdSimplexBoundary 2) J)
    (hv : IsPLHomeomorphOn v (stdSimplexBoundary 2) J) :
    ∃ ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      IsPLHomeomorphOn ψ (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
      ∀ z ∈ stdSimplexBoundary 2, u (ψ z) = v z := by
  let ψ := Function.invFunOn u (stdSimplexBoundary 2) ∘ v
  refine ⟨ψ, hv.trans hu.symm, ?_⟩
  intro z hz
  exact hu.bijOn.invOn_invFunOn.2 (hv.bijOn.mapsTo hz)

/-- Ordered level data and their actual sheet pairing, produced from
the geometric circles.  The last conclusion derives exact two-point
fibers from the global two-sheet bound. -/
theorem exists_ordered_pair_coordinates
    {A C₀ C₁ : Set E} {J : Set F} {h : (Fin 3 → ℝ) × ℝ → E} {f : E → F}
    (hh : IsPLHomeomorphOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    (hC₀ : IsPLSphere 1 C₀) (hC₁ : IsPLSphere 1 C₁)
    (hC₀A : C₀ ⊆ A \ (h '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {1})))
    (hC₁A : C₁ ⊆ A \ (h '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {1})))
    (hC₀ess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = C₀)
    (hC₁ess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = C₁)
    (hdis : Disjoint C₀ C₁)
    (hf₀ : IsPLHomeomorphOn f C₀ J) (hf₁ : IsPLHomeomorphOn f C₁ J)
    (hcard : ∀ y : F, (A ∩ f ⁻¹' {y}).encard ≤ 2) :
    ∃ (g : (Fin 3 → ℝ) × ℝ → E) (a b : ℝ) (ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A ∧
      g '' (stdSimplexBoundary 2 ×ˢ {0}) = h '' (stdSimplexBoundary 2 ×ˢ {0}) ∧
      (∀ z ∈ stdSimplexBoundary 2, g (z, 1) = h (z, 1)) ∧
      0 < a ∧ a < b ∧ b < 1 ∧
      IsPLHomeomorphOn ψ (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
      (∀ z ∈ stdSimplexBoundary 2, f (g (ψ z, a)) = f (g (z, b))) ∧
      IsPLHomeomorphOn (fun z => f (g (z, b))) (stdSimplexBoundary 2) J ∧
      (∀ z ∈ stdSimplexBoundary 2, ∀ x ∈ A, f x = f (g (z, b)) →
        x = g (ψ z, a) ∨ x = g (z, b)) := by
  classical
  let C : Set (Set E) := {C₀, C₁}
  have h0 : C₀ ∈ C := by simp [C]
  have h1 : C₁ ∈ C := by simp [C]
  have hCsph : ∀ c ∈ C, IsPLSphere 1 c := by
    intro c hc
    simp only [C, mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact hC₀
    · exact hC₁
  have hCA : ∀ c ∈ C, c ⊆ A \ (h '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {1})) := by
    intro c hc
    simp only [C, mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact hC₀A
    · exact hC₁A
  have hCess : ∀ c ∈ C, ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = c := by
    intro c hc
    simp only [C, mem_insert_iff, mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact hC₀ess
    · exact hC₁ess
  have hCd : C.PairwiseDisjoint id := by
    intro c hc d hd hcd
    simp only [C, mem_insert_iff, mem_singleton_iff] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact False.elim (hcd rfl)
    · exact hdis
    · exact hdis.symm
    · exact False.elim (hcd rfl)
  obtain ⟨g, s, hg, hg0, hg1, hgC⟩ :=
    AnnulusEssentialLevels.exists_essential_levels_fix_late hh (by simp [C]) hCsph hCA hCess hCd
  have hs0 := (hgC C₀ h0).1
  have hs1 := (hgC C₁ h1).1
  have hneq : s C₀ ≠ s C₁ := by
    intro heq
    have hsame : C₀ = C₁ := (hgC C₀ h0).2.symm.trans (by rw [heq]; exact (hgC C₁ h1).2)
    obtain ⟨x, hx⟩ := hC₀.isConnected.nonempty
    exact disjoint_left.mp hdis hx (hsame ▸ hx)
  have hF0 := level_restriction hg (Ioo_subset_Icc_self hs0) (hgC C₀ h0).2 hf₀
  have hF1 := level_restriction hg (Ioo_subset_Icc_self hs1) (hgC C₁ h1).2 hf₁
  have finish : ∀ a b : ℝ, 0 < a → a < b → b < 1 →
      IsPLHomeomorphOn (fun z => f (g (z, a))) (stdSimplexBoundary 2) J →
      IsPLHomeomorphOn (fun z => f (g (z, b))) (stdSimplexBoundary 2) J →
      ∃ ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
        IsPLHomeomorphOn ψ (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
        (∀ z ∈ stdSimplexBoundary 2, f (g (ψ z, a)) = f (g (z, b))) ∧
        (∀ z ∈ stdSimplexBoundary 2, ∀ x ∈ A, f x = f (g (z, b)) →
          x = g (ψ z, a) ∨ x = g (z, b)) := by
    intro a b ha hab hb hFa hFb
    obtain ⟨ψ, hψ, hpair⟩ := exists_actual_pairing hFa hFb
    refine ⟨ψ, hψ, hpair, ?_⟩
    intro z hz x hx hfx
    have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, (hab.trans hb).le⟩
    have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨(ha.trans hab).le, hb.le⟩
    have hza : (ψ z, a) ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hψ.bijOn.mapsTo hz, ha01⟩
    have hzb : (z, b) ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := ⟨hz, hb01⟩
    have hne : g (ψ z, a) ≠ g (z, b) := by
      intro heq
      have heq' := hg.bijOn.injOn hza hzb heq
      exact (ne_of_lt hab) (congrArg Prod.snd heq')
    have hfib := fiber_eq_pair_of_encard_le_two f A (hg.bijOn.mapsTo hza)
      (hg.bijOn.mapsTo hzb) hne (hpair z hz) rfl (hcard (f (g (z, b))))
    have hmem : x ∈ A ∩ f ⁻¹' {f (g (z, b))} := ⟨hx, hfx⟩
    rw [hfib] at hmem
    exact hmem
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · obtain ⟨ψ, hψ, hpair, hfib⟩ := finish (s C₀) (s C₁) hs0.1 hlt hs1.2 hF0 hF1
    exact ⟨g, s C₀, s C₁, ψ, hg, hg0, hg1, hs0.1, hlt, hs1.2, hψ, hpair, hF1, hfib⟩
  · obtain ⟨ψ, hψ, hpair, hfib⟩ := finish (s C₁) (s C₀) hs1.1 hgt hs0.2 hF1 hF0
    exact ⟨g, s C₁, s C₀, ψ, hg, hg0, hg1, hs1.1, hgt, hs0.2, hψ, hpair, hF0, hfib⟩

end RauzyN4.AnnulusPairedCircleCoordinates

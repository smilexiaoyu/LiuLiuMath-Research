import RauzyN4.ReturningArcAnnularMap

/-!
Actual whole-source late fibers survive the source cross-regluing.
The new source pullback is internally injective above every original
point away from the two cuts.  Consequently an old singleton fiber
there remains an actual singleton fiber of the reglued annulus.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcCleanLate

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open RauzyN4.ReturningArcCrossGlue RauzyN4.ReturningAnnulusSource
open RauzyN4.ReturningArcHolePreservation RauzyN4.ReturningArcAnnularMap
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def pullback {U₁ U₂ U₃ A C : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g) (x : Plane) : Plane :=
  if x ∈ R.P' then
    if R.h x ∈ R.P then R.f₁ (R.h x) else R.f₂ (R.h x)
  else R.f₃ x

private theorem pullback_left {U₁ U₂ U₃ A C : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g) {x : Plane} (hx : x ∈ R.P') (hhx : R.h x ∈ R.P) :
    pullback R x = R.f₁ (R.h x) := by rw [pullback, if_pos hx, if_pos hhx]

private theorem pullback_middle {U₁ U₂ U₃ A C : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g) {x : Plane} (hx : x ∈ R.P') (hhx : R.h x ∉ R.P) :
    pullback R x = R.f₂ (R.h x) := by rw [pullback, if_pos hx, if_neg hhx]

private theorem pullback_right {U₁ U₂ U₃ A C : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g) {x : Plane} (hx : x ∉ R.P') :
    pullback R x = R.f₃ x := by rw [pullback, if_neg hx]

/-- The actual source cross-regluing creates no multiplicity over
an original source point outside the two actual cuts. -/
theorem pullback_injective_outside_cuts
    {U₁ U₂ U₃ A C : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g)
    (h₁₂ : U₁ ∩ U₂ = A) (h₂₃ : U₂ ∩ U₃ = C) (h₁₃ : Disjoint U₁ U₃)
    {x y : Plane} (hx : x ∈ R.P' ∪ R.Q') (hy : y ∈ R.P' ∪ R.Q')
    (heq : pullback R x = pullback R y) (havoid : pullback R x ∉ A ∪ C) : x = y := by
  by_cases hxP : x ∈ R.P'
  · by_cases hhxP : R.h x ∈ R.P
    · by_cases hyP : y ∈ R.P'
      · by_cases hhyP : R.h y ∈ R.P
        · rw [pullback_left R hxP hhxP, pullback_left R hyP hhyP] at heq
          exact R.map_first.bijOn.injOn hxP hyP (R.map_left.bijOn.injOn hhxP hhyP heq)
        · have hhyQ := (R.map_first.bijOn.mapsTo hyP).resolve_left hhyP
          rw [pullback_left R hxP hhxP, pullback_middle R hyP hhyP] at heq
          apply (havoid ?_).elim
          rw [pullback_left R hxP hhxP]
          exact Or.inl (h₁₂.subset ⟨R.map_left.bijOn.mapsTo hhxP,
            heq.symm ▸ R.map_middle.bijOn.mapsTo hhyQ⟩)
      · have hyQ := hy.resolve_left hyP
        rw [pullback_left R hxP hhxP, pullback_right R hyP] at heq
        exact (disjoint_left.mp h₁₃ (R.map_left.bijOn.mapsTo hhxP)
          (heq.symm ▸ R.map_right.bijOn.mapsTo hyQ)).elim
    · have hhxQ := (R.map_first.bijOn.mapsTo hxP).resolve_left hhxP
      by_cases hyP : y ∈ R.P'
      · by_cases hhyP : R.h y ∈ R.P
        · rw [pullback_middle R hxP hhxP, pullback_left R hyP hhyP] at heq
          apply (havoid ?_).elim
          rw [pullback_middle R hxP hhxP]
          exact Or.inl (h₁₂.subset ⟨heq.symm ▸ R.map_left.bijOn.mapsTo hhyP,
            R.map_middle.bijOn.mapsTo hhxQ⟩)
        · have hhyQ := (R.map_first.bijOn.mapsTo hyP).resolve_left hhyP
          rw [pullback_middle R hxP hhxP, pullback_middle R hyP hhyP] at heq
          exact R.map_first.bijOn.injOn hxP hyP (R.map_middle.bijOn.injOn hhxQ hhyQ heq)
      · have hyQ := hy.resolve_left hyP
        rw [pullback_middle R hxP hhxP, pullback_right R hyP] at heq
        apply (havoid ?_).elim
        rw [pullback_middle R hxP hhxP]
        exact Or.inr (h₂₃.subset ⟨R.map_middle.bijOn.mapsTo hhxQ,
          heq.symm ▸ R.map_right.bijOn.mapsTo hyQ⟩)
  · have hxQ := hx.resolve_left hxP
    by_cases hyP : y ∈ R.P'
    · by_cases hhyP : R.h y ∈ R.P
      · rw [pullback_right R hxP, pullback_left R hyP hhyP] at heq
        exact (disjoint_left.mp h₁₃ (heq.symm ▸ R.map_left.bijOn.mapsTo hhyP)
          (R.map_right.bijOn.mapsTo hxQ)).elim
      · have hhyQ := (R.map_first.bijOn.mapsTo hyP).resolve_left hhyP
        rw [pullback_right R hxP, pullback_middle R hyP hhyP] at heq
        apply (havoid ?_).elim
        rw [pullback_right R hxP]
        exact Or.inr (h₂₃.subset ⟨heq.symm ▸ R.map_middle.bijOn.mapsTo hhyQ,
          R.map_right.bijOn.mapsTo hxQ⟩)
    · have hyQ := hy.resolve_left hyP
      rw [pullback_right R hxP, pullback_right R hyP] at heq
      exact R.map_right.bijOn.injOn hxQ hyQ heq

private theorem finalDomain_subset
    {U₁ U₂ U₃ A C Z : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g) : finalDomain R Z ⊆ R.P' ∪ R.Q' := by
  rintro x (hx | hx)
  · exact Or.inl hx.1
  · exact Or.inr hx.1

theorem pullback_mem_source
    {U₁ U₂ U₃ A C Z : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g) (hAZ : A ⊆ Z)
    {x : Plane} (hx : x ∈ finalDomain R Z) : pullback R x ∈ Z := by
  by_cases hxP : x ∈ R.P'
  · by_cases hhxP : R.h x ∈ R.P
    · rw [pullback_left R hxP hhxP]
      rcases hx with hxL | hxR
      · rcases hxL.2 with hhL | hhR
        · exact hhL.2
        · exact hAZ (R.first_left_image.subset ⟨R.h x, ⟨hhxP, hhR.1⟩, rfl⟩)
      · have hhA' := R.final_left_image.subset ⟨x, ⟨hxP, hxR.1⟩, rfl⟩
        exact hAZ (R.first_left_image.subset
          ⟨R.h x, ⟨hhxP, R.remaining_subset hhA'⟩, rfl⟩)
    · rw [pullback_middle R hxP hhxP]
      rcases hx with hxL | hxR
      · rcases hxL.2 with hhL | hhR
        · exact (hhxP hhL.1).elim
        · exact hhR.2
      · have hhA' := R.final_left_image.subset ⟨x, ⟨hxP, hxR.1⟩, rfl⟩
        exact hAZ (R.remaining_map.bijOn.mapsTo hhA')
  · rw [pullback_right R hxP]
    rcases hx with hxL | hxR
    · exact (hxP hxL.1).elim
    · exact hxR.2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem target_eq_pullback
    {U₁ U₂ U₃ A C Z : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g) (hAZ : A ⊆ Z)
    {f H G : Plane → F}
    (hH₁ : EqOn H (f ∘ R.f₁) (R.P ∩ R.f₁ ⁻¹' Z))
    (hH₂ : EqOn H (f ∘ R.f₂) (R.Q ∩ R.f₂ ⁻¹' Z))
    (hG₁ : EqOn G (H ∘ R.h) (R.P' ∩ R.h ⁻¹' firstDomain R Z))
    (hG₂ : EqOn G (f ∘ R.f₃) (R.Q' ∩ R.f₃ ⁻¹' Z))
    {x : Plane} (hx : x ∈ finalDomain R Z) : G x = f (pullback R x) := by
  have hpx := pullback_mem_source R hAZ hx
  by_cases hxP : x ∈ R.P'
  · by_cases hhxP : R.h x ∈ R.P
    · rw [pullback_left R hxP hhxP] at hpx ⊢
      exact (hG₁ ⟨hxP, Or.inl ⟨hhxP, hpx⟩⟩).trans (hH₁ ⟨hhxP, hpx⟩)
    · have hhxQ := (R.map_first.bijOn.mapsTo hxP).resolve_left hhxP
      rw [pullback_middle R hxP hhxP] at hpx ⊢
      exact (hG₁ ⟨hxP, Or.inr ⟨hhxQ, hpx⟩⟩).trans (hH₂ ⟨hhxQ, hpx⟩)
  · have hxQ := (finalDomain_subset R hx).resolve_left hxP
    rw [pullback_right R hxP] at hpx ⊢
    exact hG₂ ⟨hxQ, hpx⟩

/-- An actual old singleton fiber away from both cuts remains a
whole-source singleton fiber after the two actual gluings. -/
theorem singleton_fiber_transport
    {U₁ U₂ U₃ A C Z : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g)
    (h₁₂ : U₁ ∩ U₂ = A) (h₂₃ : U₂ ∩ U₃ = C) (h₁₃ : Disjoint U₁ U₃) (hAZ : A ⊆ Z)
    {f H G : Plane → F}
    (hH₁ : EqOn H (f ∘ R.f₁) (R.P ∩ R.f₁ ⁻¹' Z))
    (hH₂ : EqOn H (f ∘ R.f₂) (R.Q ∩ R.f₂ ⁻¹' Z))
    (hG₁ : EqOn G (H ∘ R.h) (R.P' ∩ R.h ⁻¹' firstDomain R Z))
    (hG₂ : EqOn G (f ∘ R.f₃) (R.Q' ∩ R.f₃ ⁻¹' Z))
    {z x₀ : Plane} (hclean : Z ∩ f ⁻¹' {f z} = {z}) (hz : z ∉ A ∪ C)
    (hx₀ : x₀ ∈ finalDomain R Z) (hx₀map : G x₀ = f z) :
    finalDomain R Z ∩ G ⁻¹' {G x₀} = {x₀} := by
  have hpoint (x : Plane) (hx : x ∈ finalDomain R Z) (hmap : G x = f z) : pullback R x = z := by
    apply mem_singleton_iff.mp
    apply hclean.subset
    exact ⟨pullback_mem_source R hAZ hx,
      (target_eq_pullback R hAZ hH₁ hH₂ hG₁ hG₂ hx).symm.trans hmap⟩
  have hp₀ := hpoint x₀ hx₀ hx₀map
  ext x
  constructor
  · rintro ⟨hx, hxeq⟩
    have hp := hpoint x hx (hxeq.trans hx₀map)
    exact pullback_injective_outside_cuts R h₁₂ h₂₃ h₁₃
      (finalDomain_subset R hx) (finalDomain_subset R hx₀) (hp.trans hp₀.symm)
      (fun h => hz (hp ▸ h))
  · intro hx
    have hxx₀ : x = x₀ := mem_singleton_iff.mp hx
    subst x
    exact ⟨hx₀, rfl⟩

/-- The internally produced standard annulus keeps every specified
late point as a singleton fiber against the entire new annulus. -/
theorem result_clean_late
    {D A C Z : Set Plane} {g : Plane → Plane} {κ : Source → Plane} {f : Plane → F}
    (T : Result D A C Z g κ f) (hAZ : A ⊆ Z)
    (hclean : ∀ x ∈ circle, Z ∩ f ⁻¹' {f (κ (x, 1))} = {κ (x, 1)})
    (havoid : ∀ x ∈ circle, κ (x, 1) ∉ A ∪ C) :
    ∀ x ∈ circle,
      annulus ∩ (T.G ∘ T.ψ) ⁻¹' {T.G (T.ψ (x, 1))} = {(x, 1)} := by
  intro x hx
  have hxA : (x, (1 : ℝ)) ∈ annulus := ⟨hx, zero_le_one, le_rfl⟩
  have hs := singleton_fiber_transport T.source T.left_inter T.right_inter
    T.outside_disjoint hAZ T.first_left T.first_right T.final_left T.final_right
    (hclean x hx) (havoid x hx) (T.parametrization.bijOn.mapsTo hxA) (T.late_exact x hx)
  ext y
  constructor
  · rintro ⟨hy, hyeq⟩
    have hψeq : T.ψ y = T.ψ (x, 1) :=
      mem_singleton_iff.mp (hs.subset ⟨T.parametrization.bijOn.mapsTo hy, hyeq⟩)
    exact T.parametrization.bijOn.injOn hy hxA hψeq
  · intro hy
    have hyx : y = (x, 1) := mem_singleton_iff.mp hy
    subst y
    exact ⟨hxA, rfl⟩

end RauzyN4.ReturningArcCleanLate

import RauzyN4.ReturningArcBoundary
import RauzyN4.ReturningArcCleanLate

/-!
Relative boundary conditions for the actual cross-reglued annulus.
The old properness and old clean late loop imply exact new properness,
the specified late loop pointwise, and whole-source clean late fibers.
Early boundary values remain in the old early boundary image.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcProper

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open RauzyN4.ReturningArcCrossGlue RauzyN4.ReturningAnnulusSource
open RauzyN4.ReturningArcHolePreservation RauzyN4.ReturningArcAnnularMap
open RauzyN4.ReturningArcBoundary RauzyN4.ReturningArcCleanLate
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem early_sub_annulus : early ⊆ annulus := by
  rintro x ⟨hx, ht⟩
  exact ⟨hx, ht.symm ▸ ⟨le_rfl, zero_le_one⟩⟩

private theorem late_sub_annulus : late ⊆ annulus := by
  rintro x ⟨hx, ht⟩
  exact ⟨hx, ht.symm ▸ ⟨zero_le_one, le_rfl⟩⟩

private theorem pullback_frontier_iff
    {D U₁ U₂ U₃ A C : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g)
    (hleft : ∀ x ∈ R.P', R.h x ∈ R.P →
      (x ∈ frontier (R.P' ∪ R.Q') ↔ R.f₁ (R.h x) ∈ frontier D))
    (hmiddle : ∀ x ∈ R.P', R.h x ∈ R.Q →
      (x ∈ frontier (R.P' ∪ R.Q') ↔ R.f₂ (R.h x) ∈ frontier D))
    (hright : ∀ x ∈ R.Q', x ∈ frontier (R.P' ∪ R.Q') ↔ R.f₃ x ∈ frontier D)
    {x : Plane} (hx : x ∈ R.P' ∪ R.Q') :
    x ∈ frontier (R.P' ∪ R.Q') ↔ pullback R x ∈ frontier D := by
  by_cases hxP : x ∈ R.P'
  · by_cases hhxP : R.h x ∈ R.P
    · rw [pullback, if_pos hxP, if_pos hhxP]
      exact hleft x hxP hhxP
    · rw [pullback, if_pos hxP, if_neg hhxP]
      exact hmiddle x hxP ((R.map_first.bijOn.mapsTo hxP).resolve_left hhxP)
  · rw [pullback, if_neg hxP]
    exact hright x (hx.resolve_left hxP)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual result inherits exact relative properness and the
old early boundary image.  A possible repeated early loop causes no
extra hypothesis. -/
theorem result_proper
    {D A C Z : Set Plane} {g : Plane → Plane} {κ : Source → Plane} {f : Plane → F}
    (T : Result D A C Z g κ f)
    (hA : IsPLBall 1 A) (hC : IsPLBall 1 C) (hAC : Disjoint A C)
    {a₀ a₁ c₀ c₁ : Plane}
    (hcutA : Schoenflies.IsCrosscut (frontier D) A a₀ a₁)
    (hcutC : Schoenflies.IsCrosscut (frontier D) C c₀ c₁)
    (hg : IsPLHomeomorphOn g A C) (hAZ : A ⊆ Z)
    {Bd : Set F} (hproper : Z ∩ f ⁻¹' Bd = frontier D ∪ κ '' late)
    (hclean : ∀ x ∈ circle, Z ∩ f ⁻¹' {f (κ (x, 1))} = {κ (x, 1)})
    (havoid : ∀ x ∈ circle, κ (x, 1) ∉ A ∪ C) :
    (annulus ∩ (T.G ∘ T.ψ) ⁻¹' Bd = early ∪ late) ∧
      (T.G ∘ T.ψ) '' early ⊆ f '' frontier D := by
  obtain ⟨hleft, hmiddle, hright⟩ := source_boundary_reading T.source
    T.left_ball T.middle_ball T.right_ball T.cover T.left_inter T.right_inter
    T.outside_disjoint hA hC hAC hcutA hcutC hg
  let u := pullback T.source ∘ T.ψ
  have hu (x : Source) (hx : x ∈ annulus) : u x ∈ Z :=
    pullback_mem_source T.source hAZ (T.parametrization.bijOn.mapsTo hx)
  have heq (x : Source) (hx : x ∈ annulus) : T.G (T.ψ x) = f (u x) :=
    target_eq_pullback T.source hAZ T.first_left T.first_right T.final_left T.final_right
      (T.parametrization.bijOn.mapsTo hx)
  have hfront (x : Source) (hx : x ∈ annulus) : u x ∈ frontier D ↔ x ∈ early := by
    have hyDisk := T.capped_parametrization.bijOn.mapsTo (Or.inr hx : x ∈ capped)
    have hread := pullback_frontier_iff T.source hleft hmiddle hright hyDisk
    constructor
    · intro huF
      have hyF := hread.mpr huF
      obtain ⟨v, hv, hvx⟩ := T.early_source.symm.subset hyF
      exact T.parametrization.bijOn.injOn (early_sub_annulus hv) hx hvx ▸ hv
    · intro hxE
      exact hread.mp (T.early_source.subset ⟨x, hxE, rfl⟩)
  have hnewclean := result_clean_late T hAZ hclean havoid
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hxB⟩
      have huxB : f (u x) ∈ Bd := by rw [← heq x hx]; exact hxB
      rcases hproper.subset ⟨hu x hx, huxB⟩ with huxF | huxL
      · exact Or.inl ((hfront x hx).mp huxF)
      · obtain ⟨v, hv, hvx⟩ := huxL
        have hvpair : v = (v.1, (1 : ℝ)) := Prod.ext rfl hv.2
        have hmap : (T.G ∘ T.ψ) x = T.G (T.ψ (v.1, 1)) := by
          calc
            T.G (T.ψ x) = f (u x) := heq x hx
            _ = f (κ v) := congrArg f hvx.symm
            _ = f (κ (v.1, 1)) := congrArg (f ∘ κ) hvpair
            _ = T.G (T.ψ (v.1, 1)) := (T.late_exact v.1 hv.1).symm
        have hxpair : x = (v.1, 1) := mem_singleton_iff.mp ((hnewclean v.1 hv.1).subset ⟨hx, hmap⟩)
        exact Or.inr (hxpair.symm ▸ (show (v.1, (1 : ℝ)) ∈ late from ⟨hv.1, rfl⟩))
    · rintro (hxE | hxL)
      · have hx := early_sub_annulus hxE
        refine ⟨hx, ?_⟩
        change T.G (T.ψ x) ∈ Bd
        rw [heq x hx]
        exact (hproper.symm.subset (Or.inl ((hfront x hx).mpr hxE))).2
      · have hx := late_sub_annulus hxL
        have hxpair : x = (x.1, (1 : ℝ)) := Prod.ext rfl hxL.2
        refine ⟨hx, ?_⟩
        change T.G (T.ψ x) ∈ Bd
        rw [hxpair, T.late_exact x.1 hxL.1]
        exact (hproper.symm.subset
          (Or.inr ⟨(x.1, (1 : ℝ)), ⟨hxL.1, rfl⟩, rfl⟩)).2
  · rintro y ⟨x, hxE, rfl⟩
    have hx := early_sub_annulus hxE
    exact ⟨u x, (hfront x hx).mpr hxE, (heq x hx).symm⟩

/-- The relative actual returning-crosscut producer: all new source
data and the new annulus map are internal outputs, and exact
properness, the late loop and its whole-source singleton fibers are
preserved.  Branch removal and local injectivity are separate steps. -/
theorem exists_relative_result_of_actual_crosscuts
    {D A C B : Set Plane} (hD : IsPLBall 2 D)
    (hA : IsPLBall 1 A) (hC : IsPLBall 1 C) (hAC : Disjoint A C)
    {a₀ a₁ c₀ c₁ : Plane}
    (hcutA : Schoenflies.IsCrosscut (frontier D) A a₀ a₁)
    (hcutC : Schoenflies.IsCrosscut (frontier D) C c₀ c₁)
    {g : Plane → Plane} (hg : IsPLHomeomorphOn g A C)
    {κ : Source → Plane} (hκ : IsPLHomeomorphOn κ top B)
    (hBint : B ⊆ interior D) (hcuts : Disjoint B (A ∪ C))
    (hAZ : A ⊆ D \ (B \ κ '' late)) (hCZ : C ⊆ D \ (B \ κ '' late))
    {f : Plane → F} (hf : IsPiecewiseAffineOn f (D \ (B \ κ '' late)))
    (hmatch : EqOn f (f ∘ g) A) {Bd : Set F}
    (hproper : (D \ (B \ κ '' late)) ∩ f ⁻¹' Bd = frontier D ∪ κ '' late)
    (hclean : ∀ x ∈ circle,
      (D \ (B \ κ '' late)) ∩ f ⁻¹' {f (κ (x, 1))} = {κ (x, 1)}) :
    ∃ T : Result D A C (D \ (B \ κ '' late)) g κ f,
      annulus ∩ (T.G ∘ T.ψ) ⁻¹' Bd = early ∪ late ∧
      (T.G ∘ T.ψ) '' early ⊆ f '' frontier D ∧
      ∀ x ∈ circle,
        annulus ∩ (T.G ∘ T.ψ) ⁻¹' {T.G (T.ψ (x, 1))} = {(x, 1)} := by
  obtain ⟨T⟩ := exists_result_of_actual_crosscuts hD hA hC hAC hcutA hcutC hg
    hκ hBint hcuts hAZ hCZ hf hmatch
  have havoid : ∀ x ∈ circle, κ (x, 1) ∉ A ∪ C := by
    intro x hx
    exact disjoint_left.mp hcuts (hκ.bijOn.mapsTo ⟨hx.1, rfl⟩)
  obtain ⟨hTproper, hTearly⟩ := result_proper T hA hC hAC hcutA hcutC hg hAZ
    hproper hclean havoid
  exact ⟨T, hTproper, hTearly, result_clean_late T hAZ hclean havoid⟩

end RauzyN4.ReturningArcProper

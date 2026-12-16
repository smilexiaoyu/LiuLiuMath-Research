import RauzyN4.AnnularCrossRegluedReading
import RauzyN4.ReturningAnnulusFrontier
import RauzyN4.ReturningArcProper

/-!
The actual cross-reglued result produces the charted four-page reading.
The new charted map, its PL property, its relative properness and its
late avoidance are all derived here from the old map and the actual
source construction.  They are not additional inputs to this adapter.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcActualReading

open RauzyN4.AnnularNormalization RauzyN4.AnnularCrossSeamReading
open RauzyN4.AnnularCrossRegluedReading RauzyN4.AnnularCrossSeamWall
open RauzyN4.ReturningArcCrossGlue RauzyN4.ReturningArcHolePreservation
open RauzyN4.ReturningArcAnnularMap RauzyN4.ReturningArcChartedPasting
open RauzyN4.ReturningArcFiberReindex RauzyN4.ReturningAnnulusFrontier
open RauzyN4.ReturningAnnulusSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Model" => (ℝ × ℝ) × ℝ

theorem exists_reading_for_actual_result
    {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : FiniteSurfaceMap M) (j : M → F) (hj : Function.Injective j)
    {Full A C : Set Plane} {g : Plane → Plane} {κ : Source → Plane}
    (R : Result Full A C D.domain g κ (j ∘ D))
    (hFull : IsPLBall 2 Full)
    (hκcap : IsPLHomeomorphOn κ capped Full)
    (hκ : IsPLHomeomorphOn κ annulus D.domain)
    (hκearly : κ '' early = frontier Full)
    (hA : IsPLBall 1 A) (hC : IsPLBall 1 C) (hAC : Disjoint A C)
    {a₀ a₁ c₀ c₁ : Plane}
    (hcutA : Schoenflies.IsCrosscut (frontier Full) A a₀ a₁)
    (hcutC : Schoenflies.IsCrosscut (frontier Full) C c₀ c₁)
    (hg : IsPLHomeomorphOn g A C) (hcompat : EqOn (⇑D) (⇑D ∘ g) A)
    {BdM Γ U : Set M} {chart : Model → M}
    (hpre : D.domain ∩ (⇑D) ⁻¹' Γ = A ∪ C)
    (hcard : ∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2)
    (hproper : D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain)
    (hclean : ∀ x ∈ circle,
      D.domain ∩ (⇑D) ⁻¹' {D (κ (x, 1))} = {κ (x, 1)})
    (hnormal : ∀ y ∈ doublePointSet D D.domain,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
          (e '' (e.source ∩ BdM)) (e y))
    (T : CrossSeamTubeCore chart (D '' D.domain) (doublePointSet D D.domain) Γ U)
    (hchart : PLSeamTubeChart M chart)
    (htubeBdM : chart '' spliceCylinder ∩ BdM = chart '' spliceEndDisks)
    (havoid : Disjoint (D '' (κ '' late)) (chart '' spliceCylinder)) :
    ∃ G : Plane → M,
      IsPLOn 2 3 G (finalDomain R.source D.domain) ∧
      EqOn (j ∘ G) R.G (finalDomain R.source D.domain) ∧
      (finalDomain R.source D.domain ∩ G ⁻¹' BdM =
        frontier (finalDomain R.source D.domain)) ∧
      (∀ x ∈ circle, G (R.ψ (x, 1)) = D (κ (x, 1))) ∧
      (Nonempty (ChartedReading (finalDomain R.source D.domain) G chart) ∨
        Nonempty (ChartedReading (finalDomain R.source D.domain) G (chart ∘ crossQuarterTurn))) := by
  have hAZ : A ⊆ D.domain := fun x hx => (hpre.symm.subset (Or.inl hx)).1
  have hCZ : C ⊆ D.domain := fun x hx => (hpre.symm.subset (Or.inr hx)).1
  have hZFull := subset_outer_disk_of_punctured_param hκcap hκ
  have hcover := hZFull.trans R.cover.symm.subset
  obtain ⟨H, G, hXpoly, hYpoly, hHpl, hGpl, hH₁, hH₂, hG₁, hG₂, hGeq⟩ :=
    exists_charted_target_maps R.source R.left_ball.isPolyhedron R.middle_ball.isPolyhedron
      R.right_ball.isPolyhedron D.domainData.isPolyhedron hAZ hCZ D.isPLOn hcompat
  let Y := finalDomain R.source D.domain
  have hReq := target_eq_reindex R.source hAZ hCZ
    R.first_left R.first_right R.final_left R.final_right
  have hGval : EqOn (j ∘ G) R.G Y := by
    intro x hx
    exact (congrArg j (hGeq hx)).trans (hReq hx).symm
  have hOldFront : frontier D.domain = frontier Full ∪ κ '' late := by
    rw [frontier_eq_end_images hFull hκcap hκ hκearly, image_union, hκearly]
  have hpropF : D.domain ∩ (j ∘ D) ⁻¹' (j '' BdM) = frontier Full ∪ κ '' late := by
    have heq : D.domain ∩ (j ∘ D) ⁻¹' (j '' BdM) = D.domain ∩ (⇑D) ⁻¹' BdM := by
      ext x
      constructor
      · rintro ⟨hx, b, hb, hbx⟩
        have hxB : D x ∈ BdM := (hj hbx) ▸ hb
        exact ⟨hx, hxB⟩
      · rintro ⟨hx, hxb⟩
        exact ⟨hx, D x, hxb, rfl⟩
    rw [heq, hproper, hOldFront]
  have hcleanF : ∀ x ∈ circle,
      D.domain ∩ (j ∘ D) ⁻¹' {(j ∘ D) (κ (x, 1))} = {κ (x, 1)} := by
    intro x hx
    ext y
    constructor
    · rintro ⟨hy, hyeq⟩
      exact (hclean x hx).subset ⟨hy, hj hyeq⟩
    · intro hy
      have h := (hclean x hx).symm.subset hy
      exact ⟨h.1, congrArg j h.2⟩
  have hcutAvoid : ∀ x ∈ circle, κ (x, 1) ∉ A ∪ C := by
    intro x hx hxcuts
    have hΓ : D (κ (x, 1)) ∈ Γ := (hpre.symm.subset hxcuts).2
    have hTube : D (κ (x, 1)) ∈ chart '' spliceCylinder :=
      image_mono spliceCore_subset_spliceCylinder (T.image_spliceCore.symm.subset hΓ)
    exact Set.disjoint_left.mp havoid ⟨κ (x, 1), ⟨(x, 1), ⟨hx, rfl⟩, rfl⟩, rfl⟩ hTube
  obtain ⟨hRproper, -⟩ := RauzyN4.ReturningArcProper.result_proper R
    hA hC hAC hcutA hcutC hg hAZ hpropF hcleanF hcutAvoid
  have hGstandard : annulus ∩ (G ∘ R.ψ) ⁻¹' BdM = early ∪ late := by
    ext p
    constructor
    · rintro ⟨hp, hpB⟩
      apply hRproper.subset
      refine ⟨hp, ?_⟩
      change R.G (R.ψ p) ∈ j '' BdM
      rw [← hGval (R.parametrization.bijOn.mapsTo hp)]
      exact ⟨G (R.ψ p), hpB, rfl⟩
    · intro hp
      have hRp := hRproper.symm.subset hp
      refine ⟨hRp.1, ?_⟩
      obtain ⟨b, hb, hbp⟩ := hRp.2
      have hGvp := hGval (R.parametrization.bijOn.mapsTo hRp.1)
      have hbeq : b = G (R.ψ p) := hj (hbp.trans hGvp.symm)
      change G (R.ψ p) ∈ BdM
      exact hbeq ▸ hb
  have hYfront : frontier Y = R.ψ '' (early ∪ late) :=
    frontier_eq_end_images R.source.final_ball R.capped_parametrization
      R.parametrization R.early_source
  have hGproper : Y ∩ G ⁻¹' BdM = frontier Y := by
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      obtain ⟨p, hp, hpx⟩ := R.parametrization.bijOn.surjOn hx
      have hpB : G (R.ψ p) ∈ BdM := by rw [hpx]; exact hxB
      rw [hYfront]
      exact ⟨p, hGstandard.subset ⟨hp, hpB⟩, hpx⟩
    · intro hx
      obtain ⟨p, hp, hpx⟩ := hYfront.subset hx
      have hp' := hGstandard.symm.subset hp
      refine ⟨?_, ?_⟩
      · rw [← hpx]
        exact R.parametrization.bijOn.mapsTo hp'.1
      · change G x ∈ BdM
        rw [← hpx]
        exact hp'.2
  have hLate : ∀ x ∈ circle, G (R.ψ (x, 1)) = D (κ (x, 1)) := by
    intro x hx
    apply hj
    exact (hGval (R.parametrization.bijOn.mapsTo ⟨hx, zero_le_one, le_rfl⟩)).trans
      (R.late_exact x hx)
  have hLateImage : G '' (R.ψ '' late) = D '' (κ '' late) := by
    rw [image_image, image_image]
    apply image_congr
    intro p hp
    have hp1 : p = (p.1, (1 : ℝ)) := Prod.ext rfl hp.2
    change G (R.ψ p) = D (κ p)
    rw [hp1]
    exact hLate p.1 hp.1
  have hNewAvoid : Disjoint (G '' (R.ψ '' late)) (chart '' spliceCylinder) :=
    hLateImage.symm ▸ havoid
  refine ⟨G, hGpl, hGval, hGproper, hLate, ?_⟩
  exact exists_reading_of_actual_cross_gluing D R.source hcover R.left_inter R.right_inter
    R.outside_disjoint hA hC hAC hg hcompat hpre hcard hproper hnormal
    T hchart htubeBdM hH₁ hH₂ hG₁ hG₂ hGpl hGproper
    R.capped_parametrization R.parametrization hNewAvoid

end RauzyN4.ReturningArcActualReading

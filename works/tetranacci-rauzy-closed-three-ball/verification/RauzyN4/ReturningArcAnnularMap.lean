import RauzyN4.ReturningArcHolePreservation

/-!
Actual returning-crosscut regluing on the original punctured source.
The resulting standard annulus map is piecewise affine, has exactly
the old target image, and fixes the specified late loop pointwise.
All source cuts, gluings, the transported cap and the final annulus
parametrization are produced internally.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcAnnularMap

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open RauzyN4.ReturningArcCrossGlue RauzyN4.ReturningAnnulusSource
open RauzyN4.ReturningArcHolePreservation RauzyN4.ReturningAnnulusHole
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem late_sub_top : late ⊆ top := fun _ hx => ⟨hx.1.1, hx.2⟩

private theorem annulus_polyhedron : IsPolyhedron annulus := by
  let J := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite J.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hJ : J.space = circle := simplexBoundary_stdVertices_space 1
  change IsPolyhedron (circle ×ˢ Icc (0 : ℝ) 1)
  rw [← hJ]
  exact (isPolyhedron_space J).prod isHPolytope_Icc.isPolyhedron

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual cap reading transports target values on the late
circle through the two exact source gluings. -/
theorem CapReading.target_late_eq
    {U₁ U₂ U₃ A C Z : Set Plane} {g : Plane → Plane}
    {R : SourceData U₁ U₂ U₃ A C g} {κ κ' : Source → Plane}
    (hread : CapReading R κ κ') (hκlate : MapsTo κ late Z)
    {f H G : Plane → F}
    (hH₁ : EqOn H (f ∘ R.f₁) (R.P ∩ R.f₁ ⁻¹' Z))
    (hH₂ : EqOn H (f ∘ R.f₂) (R.Q ∩ R.f₂ ⁻¹' Z))
    (hG₁ : EqOn G (H ∘ R.h) (R.P' ∩ R.h ⁻¹' firstDomain R Z))
    (hG₂ : EqOn G (f ∘ R.f₃) (R.Q' ∩ R.f₃ ⁻¹' Z)) :
    EqOn (G ∘ κ') (f ∘ κ) late := by
  intro x hx
  have hxT : x ∈ top := late_sub_top hx
  have hκx : κ x ∈ Z := hκlate hx
  rcases hread with ⟨hP', hP, heq⟩ | ⟨hP', hQ, heq⟩ | ⟨hQ', heq⟩
  · have hfx : R.f₁ (R.h (κ' x)) ∈ Z := by
      change (R.f₁ ∘ R.h ∘ κ') x ∈ Z
      rw [heq hxT]
      exact hκx
    have hhx : R.h (κ' x) ∈ firstDomain R Z := Or.inl ⟨hP hxT, hfx⟩
    calc
      G (κ' x) = H (R.h (κ' x)) := hG₁ ⟨hP' hxT, hhx⟩
      _ = f (R.f₁ (R.h (κ' x))) := hH₁ ⟨hP hxT, hfx⟩
      _ = f (κ x) := congrArg f (heq hxT)
  · have hfx : R.f₂ (R.h (κ' x)) ∈ Z := by
      change (R.f₂ ∘ R.h ∘ κ') x ∈ Z
      rw [heq hxT]
      exact hκx
    have hhx : R.h (κ' x) ∈ firstDomain R Z := Or.inr ⟨hQ hxT, hfx⟩
    calc
      G (κ' x) = H (R.h (κ' x)) := hG₁ ⟨hP' hxT, hhx⟩
      _ = f (R.f₂ (R.h (κ' x))) := hH₂ ⟨hQ hxT, hfx⟩
      _ = f (κ x) := congrArg f (heq hxT)
  · have hfx : R.f₃ (κ' x) ∈ Z := by
      change (R.f₃ ∘ κ') x ∈ Z
      rw [heq hxT]
      exact hκx
    exact (hG₂ ⟨hQ' hxT, hfx⟩).trans (congrArg f (heq hxT))

/-- All actual geometric witnesses of the reglued annulus are kept
for later local-sheet and branch-count arguments. -/
structure Result (D A C Z : Set Plane) (g : Plane → Plane)
    (κ : Source → Plane) (f : Plane → F) where
  U₁ : Set Plane
  U₂ : Set Plane
  U₃ : Set Plane
  left_ball : IsPLBall 2 U₁
  middle_ball : IsPLBall 2 U₂
  right_ball : IsPLBall 2 U₃
  cover : U₁ ∪ U₂ ∪ U₃ = D
  left_inter : U₁ ∩ U₂ = A
  right_inter : U₂ ∩ U₃ = C
  outside_disjoint : Disjoint U₁ U₃
  source : SourceData U₁ U₂ U₃ A C g
  H : Plane → F
  G : Plane → F
  first_pl : IsPiecewiseAffineOn H (firstDomain source Z)
  final_pl : IsPiecewiseAffineOn G (finalDomain source Z)
  first_left : EqOn H (f ∘ source.f₁) (source.P ∩ source.f₁ ⁻¹' Z)
  first_right : EqOn H (f ∘ source.f₂) (source.Q ∩ source.f₂ ⁻¹' Z)
  final_left : EqOn G (H ∘ source.h) (source.P' ∩ source.h ⁻¹' firstDomain source Z)
  final_right : EqOn G (f ∘ source.f₃) (source.Q' ∩ source.f₃ ⁻¹' Z)
  ψ : Source → Plane
  capped_parametrization : IsPLHomeomorphOn ψ capped (source.P' ∪ source.Q')
  early_source : ψ '' early = frontier (source.P' ∪ source.Q')
  parametrization : IsPLHomeomorphOn ψ annulus (finalDomain source Z)
  annulus_pl : IsPiecewiseAffineOn (G ∘ ψ) annulus
  late_exact : ∀ x ∈ circle, G (ψ (x, 1)) = f (κ (x, 1))
  image_eq : (G ∘ ψ) '' annulus = f '' Z

/-- Produce the actual standard annulus map after cross-regluing
the two specified returning cuts.  Neither cap location nor any new
source triangulation, chart, seam equality or target extension is an
input.  The result does not yet assert local injectivity or a decrease
of the double-branch count. -/
theorem exists_result_of_actual_crosscuts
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
    (hmatch : EqOn f (f ∘ g) A) :
    Nonempty (Result D A C (D \ (B \ κ '' late)) g κ f) := by
  let Z := D \ (B \ κ '' late)
  obtain ⟨χ, _, _, hχ, _, _⟩ := exists_punctured_disk_param_fixed_cap hD hκ hBint
  have hZ : IsPolyhedron Z := by
    have h := annulus_polyhedron.image_of_isPiecewiseAffineOn
      hχ.isPiecewiseAffineOn hχ.bijOn.injOn
    rwa [hχ.image_eq] at h
  obtain ⟨U₁, U₂, U₃, R, X, Y, H, G, hU₁, hU₂, hU₃, hcover, h₁₂, h₂₃, h₁₃,
      hX, hY, hXp, hYp, hH, hG, hH₁, hH₂, hG₁, hG₂, himage⟩ :=
    exists_actual_crosscut_target_map hD hA hC hAC hcutA hcutC hg hZ sdiff_subset hAZ hCZ hf hmatch
  have hX' : X = firstDomain R Z := hX
  have hY' : Y = finalDomain R Z := by
    rw [hY, hX']
    rfl
  have hH' : IsPiecewiseAffineOn H (firstDomain R Z) := hX' ▸ hH
  have hG' : IsPiecewiseAffineOn G (finalDomain R Z) := hY' ▸ hG
  have hG₁' : EqOn G (H ∘ R.h) (R.P' ∩ R.h ⁻¹' firstDomain R Z) := hX' ▸ hG₁
  obtain ⟨B', κ', hκ', hB', hhole, hread⟩ :=
    RauzyN4.ReturningArcHolePreservation.SourceData.exists_preserved_hole R
      hU₁ hU₂ hU₃ hcover h₁₂ h₂₃ h₁₃ hκ hBint hcuts
  obtain ⟨ψ, hψcap, _, hψ, hψearly, hψlate⟩ :=
    exists_punctured_disk_param_fixed_cap R.final_ball hκ' hB'
  have hψY : IsPLHomeomorphOn ψ annulus (finalDomain R Z) := hhole.symm ▸ hψ
  have hPA : IsPiecewiseAffineOn (G ∘ ψ) annulus := by
    have h := hG'.comp hψY.isPiecewiseAffineOn
    have hset : annulus ∩ ψ ⁻¹' finalDomain R Z = annulus := by
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hψY.bijOn.mapsTo hx⟩⟩
    rwa [hset] at h
  have hκlate : MapsTo κ late Z := by
    intro x hx
    exact ⟨interior_subset (hBint (hκ.bijOn.mapsTo (late_sub_top hx))),
      fun h => h.2 ⟨x, hx, rfl⟩⟩
  have hlate := RauzyN4.ReturningArcAnnularMap.CapReading.target_late_eq
    hread hκlate hH₁ hH₂ hG₁' hG₂
  refine ⟨{
    U₁ := U₁, U₂ := U₂, U₃ := U₃
    left_ball := hU₁, middle_ball := hU₂, right_ball := hU₃
    cover := hcover, left_inter := h₁₂, right_inter := h₂₃, outside_disjoint := h₁₃
    source := R, H := H, G := G, first_pl := hH', final_pl := hG'
    first_left := hH₁, first_right := hH₂, final_left := hG₁', final_right := hG₂
    ψ := ψ, capped_parametrization := hψcap, early_source := hψearly
    parametrization := hψY, annulus_pl := hPA
    late_exact := ?_, image_eq := ?_ }⟩
  · intro x hx
    rw [hψlate x hx]
    exact hlate ⟨hx, rfl⟩
  · rw [image_comp, hψY.image_eq, ← hY']
    exact himage

end RauzyN4.ReturningArcAnnularMap

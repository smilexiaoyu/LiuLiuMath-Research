import RauzyN4.ReturningArcFiberReindex

/-!
The two actual source gluings paste maps directly into the actual
charted ambient manifold.  They are pasted only on the old map's
preimage domain.  The source cap has no target-map extension.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcChartedPasting

open RauzyN4.ReturningArcCrossGlue RauzyN4.ReturningArcHolePreservation
open RauzyN4.ReturningArcPLPasting RauzyN4.ReturningArcFiberReindex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem exists_charted_target_maps
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U₁ U₂ U₃ A C Z : Set Plane} {g : Plane → Plane}
    (R : SourceData U₁ U₂ U₃ A C g)
    (hU₁ : IsPolyhedron U₁) (hU₂ : IsPolyhedron U₂) (hU₃ : IsPolyhedron U₃)
    (hZ : IsPolyhedron Z) (hAZ : A ⊆ Z) (hCZ : C ⊆ Z)
    {f : Plane → M} (hf : IsPLOn 2 3 f Z) (hmatch : EqOn f (f ∘ g) A) :
    ∃ (H G : Plane → M),
      IsPolyhedron (firstDomain R Z) ∧ IsPolyhedron (finalDomain R Z) ∧
      IsPLOn 2 3 H (firstDomain R Z) ∧ IsPLOn 2 3 G (finalDomain R Z) ∧
      EqOn H (f ∘ R.f₁) (R.P ∩ R.f₁ ⁻¹' Z) ∧
      EqOn H (f ∘ R.f₂) (R.Q ∩ R.f₂ ⁻¹' Z) ∧
      EqOn G (H ∘ R.h) (R.P' ∩ R.h ⁻¹' firstDomain R Z) ∧
      EqOn G (f ∘ R.f₃) (R.Q' ∩ R.f₃ ⁻¹' Z) ∧
      EqOn G (f ∘ reindex R) (finalDomain R Z) := by
  let P₀ := R.P ∩ R.f₁ ⁻¹' Z
  let Q₀ := R.Q ∩ R.f₂ ⁻¹' Z
  have hP₀ : IsPolyhedron P₀ := isPolyhedron_chart_domain R.map_left hU₁ hZ
  have hQ₀ : IsPolyhedron Q₀ := isPolyhedron_chart_domain R.map_middle hU₂ hZ
  have h₁ : IsPLOn 2 3 (f ∘ R.f₁) P₀ :=
    isPLOn_comp_isPiecewiseAffineOn_of_mapsTo hf
      (R.map_left.isPiecewiseAffineOn.mono_of_isPolyhedron hP₀ inter_subset_left)
      (fun x hx => hx.2)
  have h₂ : IsPLOn 2 3 (f ∘ R.f₂) Q₀ :=
    isPLOn_comp_isPiecewiseAffineOn_of_mapsTo hf
      (R.map_middle.isPiecewiseAffineOn.mono_of_isPolyhedron hQ₀ inter_subset_left)
      (fun x hx => hx.2)
  have hagree : EqOn (f ∘ R.f₁) (f ∘ R.f₂) (P₀ ∩ Q₀) := by
    intro x hx
    have hxS : x ∈ R.P ∩ R.Q := ⟨hx.1.1, hx.2.1⟩
    have hxA : R.f₁ x ∈ A := R.first_left_image.subset ⟨x, hxS, rfl⟩
    change f (R.f₁ x) = f (R.f₂ x)
    rw [R.first_seam hxS]
    exact hmatch hxA
  letI : DecidablePred (fun x : Plane => x ∈ P₀) :=
    fun x => Classical.propDecidable (x ∈ P₀)
  let H := P₀.piecewise (f ∘ R.f₁) (f ∘ R.f₂)
  have hH : IsPLOn 2 3 H (firstDomain R Z) := by
    simpa only [H, firstDomain, P₀, Q₀] using
      (IsPLOn.piecewise_of_isClosed h₁ h₂ hP₀.isClosed hQ₀.isClosed hagree)
  have hH₁ : EqOn H (f ∘ R.f₁) P₀ := P₀.piecewise_eqOn _ _
  have hH₂ : EqOn H (f ∘ R.f₂) Q₀ := by
    intro x hx
    by_cases hxP : x ∈ P₀
    · exact (hH₁ hxP).trans (hagree ⟨hxP, hx⟩)
    · exact P₀.piecewise_eq_of_notMem _ _ hxP
  have hX : IsPolyhedron (firstDomain R Z) := hP₀.union hQ₀
  let Y₁ := R.P' ∩ R.h ⁻¹' firstDomain R Z
  let Y₂ := R.Q' ∩ R.f₃ ⁻¹' Z
  have hY₁ : IsPolyhedron Y₁ :=
    isPolyhedron_chart_domain R.map_first R.first_ball.isPolyhedron hX
  have hY₂ : IsPolyhedron Y₂ := isPolyhedron_chart_domain R.map_right hU₃ hZ
  have hg₁ : IsPLOn 2 3 (H ∘ R.h) Y₁ :=
    isPLOn_comp_isPiecewiseAffineOn_of_mapsTo hH
      (R.map_first.isPiecewiseAffineOn.mono_of_isPolyhedron hY₁ inter_subset_left)
      (fun x hx => hx.2)
  have hg₂ : IsPLOn 2 3 (f ∘ R.f₃) Y₂ :=
    isPLOn_comp_isPiecewiseAffineOn_of_mapsTo hf
      (R.map_right.isPiecewiseAffineOn.mono_of_isPolyhedron hY₂ inter_subset_left)
      (fun x hx => hx.2)
  have hgagree : EqOn (H ∘ R.h) (f ∘ R.f₃) (Y₁ ∩ Y₂) := by
    intro x hx
    have hxS : x ∈ R.P' ∩ R.Q' := ⟨hx.1.1, hx.2.1⟩
    have hxA' : R.h x ∈ R.A' := R.final_left_image.subset ⟨x, hxS, rfl⟩
    have hxA : R.f₂ (R.h x) ∈ A := R.remaining_map.bijOn.mapsTo hxA'
    change H (R.h x) = f (R.f₃ x)
    rw [R.final_seam hxS]
    exact (hH₂ ⟨R.remaining_subset hxA', hAZ hxA⟩).trans (hmatch hxA)
  letI : DecidablePred (fun x : Plane => x ∈ Y₁) :=
    fun x => Classical.propDecidable (x ∈ Y₁)
  let G := Y₁.piecewise (H ∘ R.h) (f ∘ R.f₃)
  have hG : IsPLOn 2 3 G (finalDomain R Z) := by
    simpa only [G, finalDomain, Y₁, Y₂] using
      (IsPLOn.piecewise_of_isClosed hg₁ hg₂ hY₁.isClosed hY₂.isClosed hgagree)
  have hG₁ : EqOn G (H ∘ R.h) Y₁ := Y₁.piecewise_eqOn _ _
  have hG₂ : EqOn G (f ∘ R.f₃) Y₂ := by
    intro x hx
    by_cases hxY : x ∈ Y₁
    · exact (hG₁ hxY).trans (hgagree ⟨hxY, hx⟩)
    · exact Y₁.piecewise_eq_of_notMem _ _ hxY
  exact ⟨H, G, hX, hY₁.union hY₂, hH, hG, hH₁, hH₂, hG₁, hG₂,
    target_eq_reindex R hAZ hCZ hH₁ hH₂ hG₁ hG₂⟩

end RauzyN4.ReturningArcChartedPasting

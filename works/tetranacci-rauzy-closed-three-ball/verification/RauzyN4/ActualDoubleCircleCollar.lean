import RauzyN4.PLBranchPreimageCircle
import RauzyN4.AnnularBranchOrientation

/-!
An actual connected double-circle preimage in an orientable finite
PL surface has a clean two-sided PL collar.  Recognition of the
source circle and avoidance of the intrinsic source boundary are
proved here from the original map and relative-boundary equation.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualDoubleCircleCollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {S E : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_clean_bicollar_of_connected_actual_preimage
    (K : Geometry.SimplicialComplex ℝ S) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {f : S → E} (hf : IsPiecewiseAffineOn f K.space)
    (hloc : IsLocallyInjective (K.space.domRestrict f))
    (hcard : ∀ y, (K.space ∩ f ⁻¹' {y}).encard ≤ 2)
    {Γ B : Set E} (hΓ : IsPLSphere 1 Γ) (hΓD : Γ ⊆ doublePointSet f K.space)
    (hΓB : Disjoint Γ B) (hproper : K.space ∩ f ⁻¹' B = (boundaryComplex 2 K).space)
    (hrest : IsClosed (doublePointSet f K.space \ Γ))
    (hconn : ConnectedSpace ↥(K.space ∩ f ⁻¹' Γ)) :
    IsPLSphere 1 (K.space ∩ f ⁻¹' Γ) ∧
      ∃ (W : Set S) (ρ : S × ℝ → S), IsPolyhedron W ∧
        W ⊆ K.space \ (boundaryComplex 2 K).space ∧
        W ∈ 𝓝ˢ[K.space] (K.space ∩ f ⁻¹' Γ) ∧
        IsPLHomeomorphOn ρ ((K.space ∩ f ⁻¹' Γ) ×ˢ Icc (-1 : ℝ) 1) W ∧
        (∀ x ∈ K.space ∩ f ⁻¹' Γ, ρ (x, 0) = x) ∧
        doublePointPreimage f K.space ∩ W = K.space ∩ f ⁻¹' Γ := by
  have hJ := PLBranchPreimageCircle.isPLSphere_actual_preimage_of_connected
    (isPolyhedron_space K) hf hloc hcard hΓ hΓD hconn
  have hJD : K.space ∩ f ⁻¹' Γ ⊆ doublePointPreimage f K.space :=
    fun x hx => ⟨hx.1, hΓD hx.2⟩
  have hJbd : Disjoint (K.space ∩ f ⁻¹' Γ) (boundaryComplex 2 K).space := by
    apply disjoint_left.mpr
    intro x hx hxb
    have hxB : x ∈ K.space ∩ f ⁻¹' B := by rw [hproper]; exact hxb
    exact disjoint_left.mp hΓB hx.2 hxB.2
  have hrestEq : doublePointPreimage f K.space \ (K.space ∩ f ⁻¹' Γ) =
      K.space ∩ f ⁻¹' (doublePointSet f K.space \ Γ) := by
    ext x
    constructor
    · rintro ⟨hxD, hxJ⟩
      exact ⟨hxD.1, hxD.2, fun hxΓ => hxJ ⟨hxD.1, hxΓ⟩⟩
    · rintro ⟨hxK, hxD, hxΓ⟩
      exact ⟨⟨hxK, hxD⟩, fun hxJ => hxΓ hxJ.2⟩
  have hrestSource : IsClosed (doublePointPreimage f K.space \ (K.space ∩ f ⁻¹' Γ)) := by
    rw [hrestEq]
    exact hf.continuousOn.preimage_isClosed_of_isClosed (isPolyhedron_space K).isClosed hrest
  exact ⟨hJ, AnnularBranchOrientation.exists_clean_bicollar_of_isolated_double_circle
    K hK hor f hJ hJD hJbd hrestSource⟩

end RauzyN4.ActualDoubleCircleCollar

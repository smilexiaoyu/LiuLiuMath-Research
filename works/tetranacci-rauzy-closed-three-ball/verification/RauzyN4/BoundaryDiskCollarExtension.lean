import RauzyN4.BoundaryDiskCollarCap
import RauzyN4.ActualMarkedBallWallProduct

/-!
An actual annular collar on the rim of an actual boundary disk
extends across the whole actual three-ball.  The opposite cap is
constructed internally as the literal complementary boundary disk.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BoundaryDiskCollarExtension

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- No opposite cap, product on the ball, or prescribed boundary
decomposition is assumed.  The entire given collar is fixed. -/
theorem exists_extension
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsPLBall 3 K.space) (hA : IsPLBall 2 A.space)
    (hAS : A.space ⊆ (boundaryComplex 3 K).space)
    {Walls : Set E} (w : E × ℝ → E)
    (hw : IsPLHomeomorphOn w ((boundaryComplex 2 A).space ×ˢ Icc (0 : ℝ) 1) Walls)
    (hw₀ : ∀ x ∈ (boundaryComplex 2 A).space, w (x, 0) = x)
    (hWS : Walls ⊆ (boundaryComplex 3 K).space)
    (hWA : Walls ∩ A.space = (boundaryComplex 2 A).space) :
    ∃ F : E × ℝ → E,
      IsPLHomeomorphOn F (A.space ×ˢ Icc (0 : ℝ) 1) K.space ∧
      (∀ x ∈ A.space, F (x, 0) = x) ∧
      F '' (A.space ×ˢ {(1 : ℝ)}) =
        closure ((boundaryComplex 3 K).space \ (A.space ∪ Walls)) ∧
      EqOn F w ((boundaryComplex 2 A).space ×ˢ Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨B, hBfin, hB, hBspace, hdis, hw₁, hWB, hcover⟩ :=
    BoundaryDiskCollarCap.exists_actual_cap K A hK hA hAS w hw hw₀ hWS hWA
  letI : Finite B.faces := hBfin.to_subtype
  obtain ⟨F, hF, hF₀, hF₁, hFwall⟩ :=
    ActualMarkedBallWallProduct.exists_product_preserving_wall K A B hK hA hB hdis
      w hw hw₀ hw₁ hWA hWB hcover
  exact ⟨F, hF, hF₀, hF₁.trans hBspace, hFwall⟩

end RauzyN4.BoundaryDiskCollarExtension

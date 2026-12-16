import RauzyN4.ExteriorHandleCertified

/-! Independent target for actual interior compression.  Only the previously
accepted mainline is imported here.  All new cut geometry, component counting,
continuous retractions and fundamental-group conclusions occur in the output.
The input remains an actual proper PL disk in the original finite PL core.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.InteriorCompressionGoal

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The literal cut, its actual restoring ball, and the original inclusions of
all retained components.  No component is asserted to surject onto an ambient
group merely because it retracts from the original core. -/
structure ActualInteriorCompressionData
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (D U : Set E) (r : (Fin 3 → ℝ) → E) where
  ball : Set E
  wall : Set E
  prism : (Fin 3 → ℝ) × ℝ → E
  cut : Geometry.SimplicialComplex ℝ E
  finite_faces : cut.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 3 cut
  ball_isPLBall : IsPLBall 3 ball
  ball_in_core : ball ⊆ N.space
  ball_in_open : ball ⊆ U
  disk_in_ball : D ⊆ ball
  interior_ball_in_core : interior ball ⊆ interior N.space
  disk_off_boundary_interior : D \ frontier N.space ⊆ interior ball
  disk_ball_boundary : D ∩ frontier ball = r '' stdSimplexBoundary 2
  boundary_trace : ball ∩ frontier N.space = wall
  wall_in_ball_boundary : wall ⊆ frontier ball
  prism_homeomorph :
    IsPLHomeomorphOn prism (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) ball
  central_disk : ∀ x ∈ stdSimplex ℝ (Fin 3), prism (x, 0) = r x
  wall_eq : wall = prism '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)
  cut_eq : cut.space = closure (N.space \ ball)
  cut_in_core : cut.space ⊆ N.space
  cut_in_open : cut.space ⊆ U
  cut_compact : IsCompact cut.space
  restoration : cut.space ∪ ball = N.space
  intersection_eq : cut.space ∩ ball =
    prism '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ))
  frontier_eq : frontier cut.space =
    closure (frontier N.space \ wall) ∪
      prism '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ))
  finite_components : Finite (ConnectedComponents cut.space)
  at_most_two_components :
    ∃ c₀ c₁ : ConnectedComponents cut.space, ∀ c, c = c₀ ∨ c = c₁
  component_retraction : ∀ c : ConnectedComponents cut.space,
    ∃ hsub : (connectedComponentComplex cut c).space ⊆ N.space,
    ∃ ρ : C(N.space, (connectedComponentComplex cut c).space),
      Function.LeftInverse ρ (Set.inclusion hsub) ∧
      ∀ b : (connectedComponentComplex cut c).space,
        Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
            C((connectedComponentComplex cut c).space, N.space)) b)

/-- No thickening, cut manifold, cap formula, component bound, retraction or
fundamental-group conclusion is supplied as an input hypothesis. -/
def FrozenInteriorCompressionGoal : Prop :=
  ∀ (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces],
    IsCombinatorialManifoldWithBoundary 3 N → IsConnected N.space →
    Module.finrank ℝ E = 3 →
    ∀ (c : ConnectedComponents (boundaryComplex 3 N).space)
      (D U : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D →
      D ⊆ N.space → D ∩ frontier N.space = r '' stdSimplexBoundary 2 →
      r '' stdSimplexBoundary 2 ⊆
        (connectedComponentComplex (boundaryComplex 3 N) c).space →
      IsOpen U → N.space ⊆ U →
      Nonempty (ActualInteriorCompressionData N D U r)

end RauzyN4.InteriorCompressionGoal

import RauzyN4.RelativeSurfaceCertified
import RauzyN4.ExteriorCompressionThickening

/-! Independent statement of the local exterior-handle milestone. This module
imports only the previously accepted mainline and its previously accepted
actual thickening supplement. It imports none of the new proof modules.

The input is an actual exterior disk. No assertion that such a compression
disk has already been produced for every nontrivial n4 kernel is made here.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorHandleGoal

set_option autoImplicit false
local instance closedCellTopology (n : ℕ) : TopologicalSpace (ClosedCell n) := by
  unfold ClosedCell
  infer_instance

local instance closedCellCoe (n : ℕ) : CoeOut (ClosedCell n) (EuclideanSpace ℝ (Fin n)) := by
  unfold ClosedCell
  exact ⟨Subtype.val⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Complete local surgery data, retaining literal ambient subsets, an actual
end-cap disk, its genuine attaching loop, every original basepoint, and the
original maps to the containing open set. -/
structure ActualExteriorHandleData
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (D U : Set E) (r : (Fin 3 → ℝ) → E) where
  ball : Set E
  wall : Set E
  cap : Set E
  prism : (Fin 3 → ℝ) × ℝ → E
  complex : Geometry.SimplicialComplex ℝ E
  finite_faces : complex.faces.Finite
  union_eq : complex.space = N.space ∪ ball
  manifold : IsCombinatorialManifoldWithBoundary 3 complex
  compact : IsCompact (N.space ∪ ball)
  connected : IsConnected (N.space ∪ ball)
  ball_isPLBall : IsPLBall 3 ball
  ball_inside : ball ⊆ U
  disk_inside : D ⊆ ball
  union_inside : N.space ∪ ball ⊆ U
  intersection_eq : ball ∩ N.space = wall
  wall_in_core_boundary : wall ⊆ frontier N.space
  wall_in_ball_boundary : wall ⊆ frontier ball
  prism_homeomorph :
    IsPLHomeomorphOn prism (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) ball
  central_disk : ∀ x ∈ stdSimplex ℝ (Fin 3), prism (x, 0) = r x
  wall_eq : wall = prism '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)
  frontier_eq : frontier (N.space ∪ ball) =
    (frontier N.space \ prism '' (stdSimplexBoundary 2 ×ˢ Ioo (-1 : ℝ) 1)) ∪
      prism '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ))
  cap_eq : cap = prism '' (stdSimplex ℝ (Fin 3) ×ˢ ({(-1 : ℝ)} : Set ℝ))
  cap_closed : IsClosed cap
  cap_homeomorph : ClosedCell 2 ≃ₜ cap
  cap_trace : ∀ d : ClosedCell 2, (cap_homeomorph d : E) ∈ N.space ↔
    ‖(d : EuclideanSpace ℝ (Fin 2))‖ = 1
  loop : freeLoop N.space
  loop_eq : loop = attachedTwoCellBoundaryFreeLoop cap_homeomorph
    (isPolyhedron_space N).isClosed cap_closed cap_trace
  loop_in_cap_wall : ∀ θ : loopCircle, (loop θ : E) ∈ cap ∩ wall
  surjective : ∀ b : N.space,
    Function.Surjective (FundamentalGroup.map
      (⟨Set.inclusion (subset_union_left : N.space ⊆ N.space ∪ ball),
        continuous_inclusion _⟩ : C(N.space, ↥(N.space ∪ ball))) b)
  kernel : ∀ (b : N.space) (q : Path b (loop 0)),
    MonoidHom.ker (FundamentalGroup.map
      (⟨Set.inclusion (subset_union_left : N.space ⊆ N.space ∪ ball),
        continuous_inclusion _⟩ : C(N.space, ↥(N.space ∪ ball))) b) =
      Subgroup.normalClosure
        ({loopRepresentativeAlong q (⟨loop, rfl⟩ : basedCircleLoop (loop 0))} :
          Set (FundamentalGroup N.space b))
  commutes : ∀ (hNU : N.space ⊆ U) (b : N.space),
    (FundamentalGroup.map
      (⟨Set.inclusion union_inside, continuous_inclusion _⟩ : C(↥(N.space ∪ ball), U))
        ⟨b, Or.inl b.property⟩).comp
      (FundamentalGroup.map
        (⟨Set.inclusion (subset_union_left : N.space ⊆ N.space ∪ ball),
          continuous_inclusion _⟩ : C(N.space, ↥(N.space ∪ ball))) b) =
      FundamentalGroup.map
        (⟨Set.inclusion hNU, continuous_inclusion _⟩ : C(N.space, U)) b

/-- The frozen target has no assumed thickening, no assumed union-manifold
structure, no assumed deformation retract, and no assumed fundamental-group
conclusion. It begins with the original exterior disk and boundary component. -/
def FrozenExteriorHandleGoal : Prop :=
  ∀ (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces],
    IsCombinatorialManifoldWithBoundary 3 N → IsConnected N.space →
    Module.finrank ℝ E = 3 →
    ∀ (c : ConnectedComponents (boundaryComplex 3 N).space)
      (D U : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D →
      D ∩ N.space = r '' stdSimplexBoundary 2 →
      r '' stdSimplexBoundary 2 ⊆
        (connectedComponentComplex (boundaryComplex 3 N) c).space →
      IsOpen U → D ⊆ U → N.space ⊆ U →
      Nonempty (ActualExteriorHandleData N D U r)

end RauzyN4.ExteriorHandleGoal

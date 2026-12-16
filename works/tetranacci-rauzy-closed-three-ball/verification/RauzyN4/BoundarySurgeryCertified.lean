import RauzyN4.FrozenBoundarySurgeryGoal
import RauzyN4.ActualBoundaryComponents

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BoundarySurgeryCertified

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The independent whole-boundary target, consumed unchanged.  This uses
the same actual cut and the same literal end caps in all conclusions. -/
theorem original_frozen_goal : BoundarySurgeryGoal.FrozenBoundarySurgeryGoal (E := E) := by
  intro N instN hN hdim D U r d c hboundary hnon
  refine ⟨ActualBoundarySurgery.exists_actual_boundary_surface_split_and_cap hN hdim d,
    ?_, ?_, ?_⟩
  · have h := (ActualBoundarySurgery.actual_frontier_eq_unchanged_union_affected
      hN hdim d c hboundary).1
    rw [ActualBoundarySurgery.unchanged_boundary_eq_all_other_components hN hdim c] at h
    exact h
  · have h := (ActualBoundarySurgery.actual_frontier_eq_unchanged_union_affected
      hN hdim d c hboundary).2
    rw [ActualBoundarySurgery.unchanged_boundary_eq_all_other_components hN hdim c] at h
    exact h
  · rcases ActualBoundarySurgery.exists_actual_essential_capping_cases
        hN hdim d c hboundary hnon with hconn | hsep
    · obtain ⟨a⟩ := hconn
      exact Or.inl ⟨a.surface, a.finite_faces, a.manifold, a.connected, a.orientable,
        a.space_eq, a.betti_eq, a.square_lt⟩
    · obtain ⟨a⟩ := hsep
      exact Or.inr ⟨a.left, a.right, a.left_finite, a.right_finite,
        a.left_manifold, a.right_manifold, a.left_connected, a.right_connected,
        a.left_orientable, a.right_orientable, a.left_nonsphere, a.right_nonsphere,
        a.disjoint, a.space_eq, a.betti_sum, a.left_positive, a.right_positive, a.square_sum_lt⟩

end RauzyN4.BoundarySurgeryCertified

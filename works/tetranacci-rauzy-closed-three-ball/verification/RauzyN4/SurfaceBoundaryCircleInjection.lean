import RauzyN4.SurfaceBoundaryComponentInjection

/-!
A literal polygon contained in the boundary of a connected finite
surface injects on fundamental groups when the boundary has any point
outside that polygon.  Its identification with the actual boundary
component and the choice of the other component are both internal.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceBoundaryCircleInjection

open SurfaceBoundaryComponentHomology SurfaceBoundaryComponentInjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem component_of_connected
    (B : Geometry.SimplicialComplex ℝ E) {J : Set E}
    (hJ : IsConnected J) (hJB : J ⊆ B.space) :
    ∃ c : ConnectedComponents B.space,
      J ⊆ (connectedComponentComplex B c).space := by
  obtain ⟨x, hx⟩ := hJ.nonempty
  let c : ConnectedComponents B.space := ConnectedComponents.mk ⟨x, hJB hx⟩
  have hxC : x ∈ (connectedComponentComplex B c).space := by
    rw [connectedComponentComplex_space]
    exact ⟨⟨x, hJB hx⟩, rfl, rfl⟩
  refine ⟨c, ?_⟩
  rw [connectedComponentComplex_space_eq_connectedComponentIn B c hxC]
  exact hJ.isPreconnected.subset_connectedComponentIn hx hJB

/-- The boundary circle and its complementary boundary point select
 two distinct actual connected component complexes. -/
theorem exists_distinct_boundary_components
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {J : Set E} (hJ : IsPLSphere 1 J)
    (hJB : J ⊆ (boundaryComplex 2 K).space)
    (hother : ((boundaryComplex 2 K).space \ J).Nonempty) :
    ∃ c d : ConnectedComponents (boundaryComplex 2 K).space,
      c ≠ d ∧ (connectedComponentComplex (boundaryComplex 2 K) c).space = J := by
  let B := boundaryComplex 2 K
  letI : Finite B.faces := (boundaryComplex_faces_finite 2 K).to_subtype
  obtain ⟨c, hJc⟩ := component_of_connected B hJ.isConnected hJB
  let C := connectedComponentComplex B c
  letI : Finite C.faces := (connectedComponentComplex_faces_finite B c).to_subtype
  have hB := isCombinatorialManifold_boundaryComplex K hK
  have hC : IsPLSphere 1 C.space := isPLSphere_one_of_edgeGraph_connected C
    (hB.connectedComponentComplex c)
    (edgeGraph_connected_of_isConnected_space C (isConnected_connectedComponentComplex_space B c))
  have hCJ : C.space = J := (eq_of_subset_of_isPLSphere_one hJ hC hJc).symm
  obtain ⟨y, hyB, hyJ⟩ := hother
  let d : ConnectedComponents B.space := ConnectedComponents.mk ⟨y, hyB⟩
  have hyd : y ∈ (connectedComponentComplex B d).space := by
    rw [connectedComponentComplex_space]
    exact ⟨⟨y, hyB⟩, rfl, rfl⟩
  refine ⟨c, d, ?_, hCJ⟩
  intro heq
  rw [← heq] at hyd
  exact hyJ (hCJ.subset hyd)

def circleInclusion (K : Geometry.SimplicialComplex ℝ E)
    {J : Set E} (hJK : J ⊆ K.space) : C(J, K.space) :=
  ⟨inclusion hJK, continuous_inclusion hJK⟩

theorem circle_inclusion_injective_of_other_boundary_point
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hconn : IsPreconnected K.space)
    {J : Set E} (hJ : IsPLSphere 1 J)
    (hJB : J ⊆ (boundaryComplex 2 K).space)
    (hother : ((boundaryComplex 2 K).space \ J).Nonempty) (x : J) :
    Function.Injective (FundamentalGroup.map
      (circleInclusion K (hJB.trans (boundaryComplex_space_subset 2 K))) x) := by
  obtain ⟨c, d, hcd, hCJ⟩ := exists_distinct_boundary_components K hK hJ hJB hother
  have hi := (boundary_component_detected_and_pi1_injective K hK hconn c d hcd).2
  subst J
  exact (hi x).2

end RauzyN4.SurfaceBoundaryCircleInjection

import RauzyN4.OriginalBoundaryLocalH1Certified

/-! Exact transport of an old boundary component into a shell boundary.

The only geometric inputs are the already established whole-boundary union
and disjointness formulas. A component is produced from these formulas;
no matching of components or homotopy equivalence is assumed.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ShellBoundaryComponentTransport

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite-polyhedral component remains exactly a component after adjoining
a disjoint closed set. The conclusion is equality of actual carriers. -/
theorem exists_component_eq_of_closed_disjoint_union
    (L R : Geometry.SimplicialComplex ℝ E) [Finite L.faces] [Finite R.faces]
    (B : Set E) (hB : IsClosed B) (hcover : R.space = L.space ∪ B)
    (hdis : Disjoint L.space B) (c : ConnectedComponents L.space) :
    ∃ d : ConnectedComponents R.space,
      (connectedComponentComplex R d).space =
        (connectedComponentComplex L c).space := by
  let S := connectedComponentComplex L c
  have hSconn : IsConnected S.space := isConnected_connectedComponentComplex_space L c
  have hSL : S.space ⊆ L.space := fun x hx =>
    (iUnion_connectedComponentComplex_space L).subset (mem_iUnion.mpr ⟨c, hx⟩)
  have hLR : L.space ⊆ R.space := by
    rw [hcover]
    exact subset_union_left
  obtain ⟨d, hSd⟩ := InteriorCutComponents.exists_component_containing_connected_subset
    R hSconn (hSL.trans hLR)
  have hdconn : IsConnected (connectedComponentComplex R d).space :=
    isConnected_connectedComponentComplex_space R d
  have hdcover : (connectedComponentComplex R d).space ⊆ L.space ∪ B := by
    rw [← hcover]
    exact fun x hx =>
      (iUnion_connectedComponentComplex_space R).subset (mem_iUnion.mpr ⟨d, hx⟩)
  have hdL : (connectedComponentComplex R d).space ⊆ L.space := by
    rcases subset_or_subset_of_isPreconnected_of_isClosed hdconn.isPreconnected
      (isPolyhedron_space L).isClosed hB hdis hdcover with hleft | hright
    · exact hleft
    · obtain ⟨x, hx⟩ := hSconn.nonempty
      exact (disjoint_left.mp hdis (hSL hx) (hright (hSd hx))).elim
  obtain ⟨x, hx⟩ := hSconn.nonempty
  have hdS : (connectedComponentComplex R d).space ⊆ S.space := by
    change (connectedComponentComplex R d).space ⊆
      (connectedComponentComplex L c).space
    rw [connectedComponentComplex_space_eq_connectedComponentIn L c hx]
    exact hdconn.isPreconnected.subset_connectedComponentIn (hSd hx) hdL
  exact ⟨d, Subset.antisymm hdS hSd⟩

/-- If the shell boundary is the disjoint union of the outer boundary and the
old core boundary, every old boundary component is one entire shell boundary
component. The source component and its literal carrier are retained. -/
theorem exists_old_boundary_component_in_shell
    (N K R : Geometry.SimplicialComplex ℝ E)
    [Finite N.faces] [Finite K.faces] [Finite R.faces]
    (hboundary : (boundaryComplex 3 R).space =
      (boundaryComplex 3 K).space ∪ (boundaryComplex 3 N).space)
    (hdis : Disjoint (boundaryComplex 3 K).space (boundaryComplex 3 N).space)
    (c : ConnectedComponents (boundaryComplex 3 N).space) :
    ∃ cR : ConnectedComponents (boundaryComplex 3 R).space,
      (connectedComponentComplex (boundaryComplex 3 R) cR).space =
        (connectedComponentComplex (boundaryComplex 3 N) c).space := by
  letI : Finite (boundaryComplex 3 N).faces :=
    (boundaryComplex_faces_finite 3 N).to_subtype
  letI : Finite (boundaryComplex 3 K).faces :=
    (boundaryComplex_faces_finite 3 K).to_subtype
  letI : Finite (boundaryComplex 3 R).faces :=
    (boundaryComplex_faces_finite 3 R).to_subtype
  exact exists_component_eq_of_closed_disjoint_union
    (boundaryComplex 3 N) (boundaryComplex 3 R) (boundaryComplex 3 K).space
    (isPolyhedron_space (boundaryComplex 3 K)).isClosed
    (by simpa only [union_comm] using hboundary) hdis.symm c

end RauzyN4.ShellBoundaryComponentTransport

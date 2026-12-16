import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldFaces
import DifferentialGeometry.Topology.PiecewiseLinear.RelativeDerived
import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary

/-! Density of the actual manifold interior from finite simplicial faces.

Every point lies in a face of a full-dimensional simplex. Its open simplex
misses every boundary face and its closure contains the point. This uses
only the allowed face and subdivision APIs.
-/

noncomputable section
open Set Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TerminalPLInteriorDensity

set_option autoImplicit false
set_option Elab.async false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem boundary_face_card_le (n : ℕ) (K : Geometry.SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ (boundaryComplex n K).faces) : s.card ≤ n := by
  obtain ⟨-, t, -, hst, htn, -⟩ := (mem_boundaryComplex_faces_iff n K).mp hs
  exact (Finset.card_le_card hst).trans htn

theorem carrier_subset_closure_boundary_compl
    (n : ℕ) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary n K) :
    K.space ⊆ closure (K.space \ (boundaryComplex n K).space) := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openSimplex K hx
  obtain ⟨t, ht, hst, htcard⟩ := hK.exists_face_superset_card_eq hs
  have htB : t ∉ (boundaryComplex n K).faces := by
    intro h
    have := boundary_face_card_le n K h
    omega
  have hopen : openSimplex t ⊆ K.space \ (boundaryComplex n K).space := by
    intro y hy
    exact ⟨K.convexHull_subset_space ht (openSimplex_subset_convexHull t hy),
      notMem_space_of_notMem_faces (boundaryComplex_faces_subset n K) ht htB hy⟩
  refine closure_mono hopen (convexHull_subset_closure_openSimplex
    (K.nonempty_of_mem_faces ht) ?_)
  exact convexHull_mono (Finset.coe_subset.mpr hst) (openSimplex_subset_convexHull s hxs)

end RauzyN4.TerminalPLInteriorDensity

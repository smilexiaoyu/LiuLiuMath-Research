import RauzyN4.BingSharedFacePhysical
import DifferentialGeometry.Topology.PiecewiseLinear.PiecewiseAffineSimplicial
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Set.Finite.Lemmas

noncomputable section

open Set Metric
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingActualFaceVertexCost

open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFacePhysical (face PhysicalWitness)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

/-- A finite triangulation of the actual domain on which the actual map is
affine simplex by simplex. One of its vertices realizes the full physical
displacement maximum. -/
structure FaceVertexCost (W : Set E) (φ : E → E) : Prop where
  subdivision :
    ∃ K : Geometry.SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.vertices.Finite ∧ K.space = W ∧
      (∀ σ ∈ K.faces, ∃ a : E →ᵃ[ℝ] E, EqOn φ a (convexHull ℝ (σ : Set E))) ∧
      (∃ v ∈ K.vertices, v ∈ W ∧ ∀ x ∈ W, dist (φ x) x ≤ dist (φ v) v) ∧
      ∀ ε : ℝ, (∀ x ∈ W, dist (φ x) x < ε) ↔ (∀ v ∈ K.vertices, dist (φ v) v < ε)

/-- Subdivide the polyhedron by the affine pieces of the given map. On
each simplex the affine difference from the identity passes the same
closed-ball bound as its vertices by convexity. -/
theorem face_vertex_cost_of_piecewiseAffine {W : Set E} {φ : E → E}
    (hW : IsPolyhedron W) (hne : W.Nonempty) (hp : IsPiecewiseAffineOn φ W) :
    FaceVertexCost W φ := by
  classical
  obtain ⟨K,hK,hKW⟩ := hW.exists_simplicialComplex
  let _ : Finite K.faces := hK.to_subtype
  have hpK : IsPiecewiseAffineOn φ K.space := hKW.symm ▸ hp
  obtain ⟨L,hsubl,hL,haff⟩ := hpK.exists_isSubdivision_affineOn_faces K
  have hLW : L.space = W := hsubl.space_eq.trans hKW
  have hvertices : L.vertices.Finite := Set.Finite.preimage Finset.singleton_injective.injOn hL
  have vertex {σ : Finset E} (hσ : σ ∈ L.faces) {x : E} (hx : x ∈ σ) : x ∈ L.vertices :=
    L.down_closed hσ (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
  have vertex_nonempty : L.vertices.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨σ,hσ,_⟩ := L.mem_space_iff.mp (hLW.symm ▸ hx)
    obtain ⟨u,hu⟩ := L.nonempty_of_mem_faces hσ
    exact ⟨u,vertex hσ hu⟩
  obtain ⟨v,hv,hmax⟩ := Set.exists_max_image L.vertices (fun x => dist (φ x) x)
    hvertices vertex_nonempty
  have vertex_in_face : L.vertices ⊆ W := L.vertices_subset_space.trans hLW.subset
  have bound (x : E) (hx : x ∈ W) : dist (φ x) x ≤ dist (φ v) v := by
    obtain ⟨σ,hσ,hxσ⟩ := L.mem_space_iff.mp (hLW.symm ▸ hx)
    obtain ⟨a,ha⟩ := haff σ hσ
    let d : E →ᵃ[ℝ] E := a - AffineMap.id ℝ E
    let B := closedBall (0 : E) (dist (φ v) v)
    have displacement (y : E) (hy : y ∈ convexHull ℝ (σ : Set E)) :
        dist (d y) 0 = dist (φ y) y := by
      calc
        dist (d y) 0 = ‖d y‖ := by rw [dist_zero_right]
        _ = ‖a y - y‖ := rfl
        _ = dist (a y) y := (dist_eq_norm _ _).symm
        _ = dist (φ y) y := congrArg (fun z : E => dist z y) (ha hy).symm
    have verts : (σ : Set E) ⊆ d ⁻¹' B := by
      intro y hy
      have hy' : y ∈ σ := hy
      change d y ∈ closedBall (0 : E) (dist (φ v) v)
      exact mem_closedBall.mpr
        ((displacement y (subset_convexHull ℝ (σ : Set E) hy)).trans_le (hmax y (vertex hσ hy')))
    have hc : Convex ℝ (d ⁻¹' B) := (convex_closedBall _ _).affine_preimage d
    have hxB : d x ∈ B := convexHull_min verts hc hxσ
    exact (displacement x hxσ).symm.trans_le (mem_closedBall.mp hxB)
  refine ⟨⟨L,hL,hvertices,hLW,haff,⟨v,hv,vertex_in_face hv,bound⟩,?_⟩⟩
  intro ε
  exact ⟨fun h x hx => h x (vertex_in_face hx),fun h x hx => (bound x hx).trans_lt (h v hv)⟩

/-- The triangulation comes from the verified map on the shared physical
face of the selected two cells. -/
theorem actual_face_vertex_cost {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (p : PhysicalWitness C m₀ m₁ Outer) : FaceVertexCost (face C) (m₁.boundary false) :=
  face_vertex_cost_of_piecewiseAffine p.face_disk.isPolyhedron p.face_disk.nonempty
    p.face_pl.isPiecewiseAffineOn

end RauzyN4.BingActualFaceVertexCost

import RauzyN4.CleanCorePartitionProvider
import RauzyN4.OriginalCleanCoreGeometry
import RauzyN4.FiniteFrontierPLManifold
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies

/-! Produce a finite connected PL three-manifold for the LITERAL filled
core. Every actual boundary component is one of the retained original end
surfaces; the equivalence below is a geometric output, not an input. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCleanCorePL
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalSurfaceCoreExhaustion OriginalCleanCoreGeometry
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates := Classical.decEq _
variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

theorem coordinate_isPolyhedron (C:EndSurfaceCore O hO p) (hp:p∉O) :
    IsPolyhedron (coordinates C) := by
  letI:=actualComplementFinite O hO
  have hfr:IsPolyhedron (frontier (coordinates C)):=by
    rw [coordinate_frontier]
    exact IsPolyhedron.iUnion (fun i=>isPolyhedron_space (oldSurface C i))
  have he:frontier (interior (coordinates C))=frontier (coordinates C):=by
    rw [frontier,coordinate_regular,interior_interior,frontier,(coordinate_compact C hp).isClosed.closure_eq]
  have h:=isPolyhedron_closure_of_isPolyhedron_frontier isOpen_interior
    ((coordinate_compact C hp).isBounded.subset interior_subset) (he.symm ▸ hfr)
  exact coordinate_regular C ▸ h

structure FilledPL (C:EndSurfaceCore O hO p) where
  complex:Geometry.SimplicialComplex ℝ R3Coordinates
  finite_faces:complex.faces.Finite
  manifold:IsCombinatorialManifoldWithBoundary 3 complex
  connected:IsConnected complex.space
  space_eq:complex.space=coordinates C
  boundaryEquiv:Index O ≃ ConnectedComponents (boundaryComplex 3 complex).space
  boundary_eq:∀i,(connectedComponentComplex (boundaryComplex 3 complex) (boundaryEquiv i)).space=
    (oldSurface C i).space

instance FilledPL.finite {C:EndSurfaceCore O hO p} (R:FilledPL C) : Finite R.complex.faces:=
  R.finite_faces.to_subtype

theorem exists_filled_PL (C:EndSurfaceCore O hO p) (hp:p∉O) : Nonempty (FilledPL C) := by
  letI:=actualComplementFinite O hO
  obtain ⟨R,hRf,hR⟩:=(coordinate_isPolyhedron C hp).exists_simplicialComplex
  letI:Finite R.faces:=hRf.to_subtype
  have hreg:closure (interior R.space)=R.space:=by rw [hR];exact coordinate_regular C
  have hfront:frontier R.space=⋃i:Index O,(oldSurface C i).space:=by rw [hR];exact coordinate_frontier C
  have hm:IsCombinatorialManifoldWithBoundary 3 R:=
    FiniteFrontierPLManifold.manifold_of_finite_frontiers R (oldSurface C) (oldSurface_manifold C)
      (by simp [R3Coordinates]) hreg hfront (oldSurface_disjoint C)
  have hB:(boundaryComplex 3 R).space=⋃i:Index O,(oldSurface C i).space:=by
    rw [←frontier_space_eq_boundaryComplex_space_of_finrank (by simp [R3Coordinates]) R hm,hfront]
  obtain ⟨e,he⟩:=CleanCorePartitionProvider.exists_equiv_connectedComponents_of_finite_partition (boundaryComplex 3 R)
    (fun i:Index O=>(oldSurface C i).space) (oldSurface_connected C)
    (fun i=>(isPolyhedron_space (oldSurface C i)).isClosed) (oldSurface_disjoint C) hB
  exact ⟨⟨R,hRf,hm,hR.symm ▸ coordinate_connected C hp,hR,e,he⟩⟩

theorem original_carrier {C:EndSurfaceCore O hO p} (R:FilledPL C) (hp:p∉O) :
    coordinateChart p '' R.complex.space=filled C := by
  rw [R.space_eq,coordinate_image C hp]

theorem full_boundary_image {C:EndSurfaceCore O hO p} (R:FilledPL C) :
    coordinateChart p '' (boundaryComplex 3 R.complex).space=⋃i:Index O,surface C i := by
  rw [←frontier_space_eq_boundaryComplex_space_of_finrank (by simp [R3Coordinates]) R.complex R.manifold,
    R.space_eq,coordinate_frontier,image_iUnion]
  rfl

theorem boundary_card_exact {C:EndSurfaceCore O hO p} (R:FilledPL C) :
    Nat.card (ConnectedComponents (boundaryComplex 3 R.complex).space)=Nat.card (Index O) :=
  (Nat.card_congr R.boundaryEquiv).symm

end RauzyN4.OriginalCleanCorePL

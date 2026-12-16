import RauzyN4.OriginalCompactLayer
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies

/-! A finite triangulation of the LITERAL interlayer is produced in the
fixed original coordinate chart. This does not by itself assert vertex-link
manifoldness, a product cobordism, or either genus-stability statement. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalLayerPolyhedron
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion OriginalCompactLayer
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : DecidableEq R3Coordinates := Classical.decEq _
variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

def coordinateCarrier (C D:EndSurfaceCore O hO p) (i:Index O) : Set R3Coordinates :=
  coordinateChart p ⁻¹' carrier C D i

theorem coordinate_image (C D:EndSurfaceCore O hO p) (hp:p∉O) (i:Index O) :
    coordinateChart p '' coordinateCarrier C D i=carrier C D i := by
  apply Set.image_preimage_eq_of_subset
  intro x hx
  obtain ⟨y,hy⟩:=domain_subset_range O p hp (carrier_inside_original C D i hx)
  exact ⟨stableChart y,by simpa only [coordinateChart,Function.comp_apply,stableChart.symm_apply_apply] using hy⟩

theorem coordinate_compact (C D:EndSurfaceCore O hO p) (hp:p∉O) (i:Index O) :
    IsCompact (coordinateCarrier C D i) := by
  apply (coordinateChart_open p).isEmbedding.isInducing.isCompact_preimage' (isCompact_carrier C D i)
  rw [←coordinate_image C D hp i]
  exact image_subset_range _ _

theorem coordinate_regular (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    closure (interior (coordinateCarrier C D i))=coordinateCarrier C D i := by
  let f:=coordinateChart p
  have hf:=coordinateChart_open p
  change closure (interior (f ⁻¹' carrier C D i))=f ⁻¹' carrier C D i
  rw [←hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous,
    ←hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous,carrier_regular C D hCD i]

theorem coordinate_frontier (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    frontier (coordinateCarrier C D i)=
      (connectedComponentComplex (boundaryComplex 3 C.complex) (surfaceIndex C i)).space∪
      (connectedComponentComplex (boundaryComplex 3 D.complex) (surfaceIndex D i)).space := by
  have hf:=coordinateChart_open p
  change frontier ((coordinateChart p) ⁻¹' carrier C D i)=_
  rw [←hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,carrier_frontier C D hCD i]
  change (coordinateChart p) ⁻¹' (coordinateChart p '' _∪coordinateChart p '' _)=_
  rw [preimage_union,preimage_image_eq _ hf.injective,preimage_image_eq _ hf.injective]

/-- Compactness plus regularity and the exact finite-polyhedral frontier
produce a finite triangulation, rather than assuming one. -/
theorem coordinate_isPolyhedron (C D:EndSurfaceCore O hO p) (hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) : IsPolyhedron (coordinateCarrier C D i) := by
  let LC:=connectedComponentComplex (boundaryComplex 3 C.complex) (surfaceIndex C i)
  let LD:=connectedComponentComplex (boundaryComplex 3 D.complex) (surfaceIndex D i)
  letI : Finite (boundaryComplex 3 C.complex).faces:=(boundaryComplex_faces_finite 3 C.complex).to_subtype
  letI : Finite (boundaryComplex 3 D.complex).faces:=(boundaryComplex_faces_finite 3 D.complex).to_subtype
  letI : Finite LC.faces:=(connectedComponentComplex_faces_finite _ _).to_subtype
  letI : Finite LD.faces:=(connectedComponentComplex_faces_finite _ _).to_subtype
  have hfr:IsPolyhedron (frontier (coordinateCarrier C D i)):=by
    rw [coordinate_frontier C D hCD i]
    exact (isPolyhedron_space LC).union (isPolyhedron_space LD)
  have hreg:=coordinate_regular C D hCD i
  have he:frontier (interior (coordinateCarrier C D i))=frontier (coordinateCarrier C D i):=by
    rw [frontier,hreg,interior_interior,frontier,(coordinate_compact C D hp i).isClosed.closure_eq]
  have h:=isPolyhedron_closure_of_isPolyhedron_frontier isOpen_interior
    ((coordinate_compact C D hp i).isBounded.subset interior_subset) (he.symm ▸ hfr)
  exact hreg ▸ h

theorem exists_exact_finite_complex (C D:EndSurfaceCore O hO p) (hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    ∃R:Geometry.SimplicialComplex ℝ R3Coordinates,R.faces.Finite ∧
      R.space=coordinateCarrier C D i ∧ coordinateChart p '' R.space=carrier C D i := by
  obtain ⟨R,hRf,hR⟩:=(coordinate_isPolyhedron C D hp hCD i).exists_simplicialComplex
  exact ⟨R,hRf,hR,hR ▸ coordinate_image C D hp i⟩

end RauzyN4.OriginalLayerPolyhedron

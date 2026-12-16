import RauzyN4.OriginalLayerPolyhedron
import RauzyN4.TwoFrontierPLManifold

/-! A connected finite PL THREE-MANIFOLD with exactly the two original
selected surfaces as its boundary is produced for the literal interlayer.
No product structure or second-side incompressibility is asserted. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalLayerManifold
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion OriginalCompactLayer OriginalLayerPolyhedron
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates := Classical.decEq _
variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

theorem exists_original_PL_layer (C D:EndSurfaceCore O hO p) (hp:p∉O)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    ∃R:Geometry.SimplicialComplex ℝ R3Coordinates,R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 R ∧ IsConnected R.space ∧
      R.space=coordinateCarrier C D i ∧ coordinateChart p '' R.space=carrier C D i ∧
      coordinateChart p '' (boundaryComplex 3 R).space=surface C i∪surface D i := by
  obtain ⟨R,hRf,hR,him⟩:=exists_exact_finite_complex C D hp hCD i
  letI : Finite R.faces:=hRf.to_subtype
  let LC:=connectedComponentComplex (boundaryComplex 3 C.complex) (surfaceIndex C i)
  let LD:=connectedComponentComplex (boundaryComplex 3 D.complex) (surfaceIndex D i)
  letI : Finite (boundaryComplex 3 C.complex).faces:=(boundaryComplex_faces_finite 3 C.complex).to_subtype
  letI : Finite (boundaryComplex 3 D.complex).faces:=(boundaryComplex_faces_finite 3 D.complex).to_subtype
  letI : Finite LC.faces:=(connectedComponentComplex_faces_finite _ _).to_subtype
  letI : Finite LD.faces:=(connectedComponentComplex_faces_finite _ _).to_subtype
  have hLC:IsCombinatorialManifold 2 LC:=
    (isCombinatorialManifold_boundaryComplex C.complex C.manifold).connectedComponentComplex _
  have hLD:IsCombinatorialManifold 2 LD:=
    (isCombinatorialManifold_boundaryComplex D.complex D.manifold).connectedComponentComplex _
  have hd:Disjoint LC.space LD.space:=
    (Set.disjoint_image_iff (coordinateChart_open p).injective).mp (surfaces_disjoint C D hCD i)
  have hreg:closure (interior R.space)=R.space:=by rw [hR];exact coordinate_regular C D hCD i
  have hfront:frontier R.space=LC.space∪LD.space:=by rw [hR];exact coordinate_frontier C D hCD i
  have hman:IsCombinatorialManifoldWithBoundary 3 R:=
    TwoFrontierPLManifold.manifold_of_two_frontiers R LC LD hLC hLD (by simp [R3Coordinates]) hreg hfront hd
  have hcimage:IsConnected (coordinateChart p '' R.space):=him.symm ▸ carrier_connected C D hCD i
  have hconn:IsConnected R.space:=⟨Set.image_nonempty.mp hcimage.nonempty,
    (coordinateChart_open p).isEmbedding.isInducing.isPreconnected_image.mp hcimage.isPreconnected⟩
  refine ⟨R,hRf,hman,hconn,hR,him,?_⟩
  rw [←frontier_space_eq_boundaryComplex_space_of_finrank (by simp [R3Coordinates]) R hman,hfront,Set.image_union]
  rfl

end RauzyN4.OriginalLayerManifold

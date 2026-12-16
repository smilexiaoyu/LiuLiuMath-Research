import RauzyN4.OriginalEndSurfaceCertified

/-! Connectedness of the OTHER side of each actual selected surface.
The finite-core collar is reused; no collar at infinity is supplied. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.ThreeManifold
namespace RauzyN4.OriginalRegionOppositeSide
open CollaredExteriorComponent WholeCollarBoundaryComponents EmbeddedPLCoreCollar
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFiniteTails OriginalSurfaceCoreExhaustion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Generic
variable {X S:Type*} [TopologicalSpace X] [TopologicalSpace S]
  [T2Space X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
  [CompactSpace S] [LocallyConnectedSpace S] {e:S→X} (c:TwoSidedCollar e)

theorem exterior_closure_complement_pathConnected (K:Set X)
    (hreg:closure (interior K)=K) (hc:IsConnected (interior K))
    (hf:range e=frontier K) (hs:∀q:S×ℝ,c.toFun q∈K ↔ q.2≤0)
    {x:X} (hx:x∈Kᶜ) : IsPathConnected (closure (connectedComponentIn Kᶜ x))ᶜ := by
  obtain ⟨s,he,_⟩:=every_exterior_component c K hreg hc hf hs hx
  letI : CompactSpace (connectedComponent s):=isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  letI : ConnectedSpace (connectedComponent s):=isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let d:=componentCollar c s
  have hsub:range (fun y:connectedComponent s=>e y.val)⊆frontier K:=by
    rintro y ⟨z,rfl⟩;exact hf.subset ⟨z.val,rfl⟩
  have hside:∀q:(connectedComponent s)×ℝ,d.toFun q∈K ↔ q.2≤0:=fun q=>hs (q.1.val,q.2)
  have hp:=actual_exterior_component d K hreg hc hsub hside
    (d.toFun_mem_positiveSide_of_pos (⟨s,mem_connectedComponent⟩:connectedComponent s) (by norm_num:(0:ℝ)<1))
  change connectedComponentIn Kᶜ (c.toFun (s,1))=d.positiveSide at hp
  rw [he,hp,d.closure_positiveSide,d.compl_positiveSide_union_zeroSlice]
  apply d.isOpen_negativeSide.isConnected_iff_isPathConnected.mp
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
end Generic

local instance : DecidableEq R3Coordinates := Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

theorem original_opposite_side_pathConnected (C:EndSurfaceCore O hO p) (i:Index O) :
    IsPathConnected (closure (OriginalFiniteTails.region O C.carrier i))ᶜ := by
  letI := actualComplementFinite O hO
  let N:=C.complex
  let B:=boundaryComplex 3 N
  let f:=coordinateChart p
  have hf:=coordinateChart_open p
  letI : Finite B.faces:=(boundaryComplex_faces_finite 3 N).to_subtype
  letI : CompactSpace B.space:=isCompact_iff_compactSpace.mp (isPolyhedron_space B).isCompact
  letI : LocallyConnectedSpace B.space:=locallyConnectedSpace_space B
  have hr:=image_regular f hf N.space (isPolyhedron_space N).isCompact
    (ActualTerminalBoundaryCollar.closure_interior_carrier N C.manifold (by simp [R3Coordinates]))
  have hc:IsConnected (interior (f '' N.space)):=by
    rw [←image_interior f hf]
    exact (interior_connected N C.manifold (by simp [R3Coordinates]) C.connected).image _ hf.continuous.continuousOn
  obtain ⟨d,hs⟩:=exists_embedded_outward_collar N C.manifold (by simp [R3Coordinates]) f hf
  have hfr:range (fun s:B.space=>f s.val)=frontier (f '' N.space):=by
    rw [image_frontier f hf N.space (isPolyhedron_space N).isCompact,
      frontier_space_eq_boundaryComplex_space_of_finrank (by simp [R3Coordinates]) N C.manifold]
    ext x
    constructor
    · rintro ⟨s,rfl⟩;exact ⟨s.val,s.property,rfl⟩
    · rintro ⟨s,hs,rfl⟩;exact ⟨⟨s,hs⟩,rfl⟩
  exact exterior_closure_complement_pathConnected d C.carrier hr hc hfr hs
    (representative_outside_core O C.carrier C.inside i)

end RauzyN4.OriginalRegionOppositeSide

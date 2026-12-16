import RauzyN4.RootSurfaceCollar
import RauzyN4.OpenRootExtension

/-! The actual original closed end is regular closed in its original open
domain, and its entire relative frontier is the SAME early finite PL
surface. All extension/retraction hypotheses are produced here. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRootExtension
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces OriginalRegionLayerGeometry
open OriginalRelativeLayerSource OriginalClosedSideGeometry
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}

theorem exists_original_extension (C:EndSurfaceCore O hO p)(hp:p∉O)(i:Index O) :
    Nonempty (OpenRootExtension.Data (endCoordinates C i) (rootCoordinates C i)) := by
  let V:=ambientCoordinates O p
  let U:=endCoordinates C i
  let S:=rootCoordinates C i
  let L:=connectedComponentComplex (boundaryComplex 3 C.complex) (surfaceIndex C i)
  letI:Finite L.faces:=(connectedComponentComplex_faces_finite _ _).to_subtype
  have hL:IsCombinatorialManifold 2 L:=
    (isCombinatorialManifold_boundaryComplex C.complex C.manifold).connectedComponentComplex _
  have hside:=original_closed_side C hp i
  have hSV:S⊆V:=hside.root_inside.trans hside.inside
  obtain ⟨c⟩:=RootSurfaceCollar.exists_collar L hL (by simp [R3Coordinates]) V hside.ambient_open hSV
  let f:V→SphereThree:=coordinateChart p ∘ Subtype.val
  have hf:IsOpenEmbedding f:=(coordinateChart_open p).comp hside.ambient_open.isOpenEmbedding_subtypeVal
  let K:Set V:=(Subtype.val:V→R3Coordinates) ⁻¹' U
  have hK:K=f ⁻¹' closure (regionOf C i):=by
    ext x
    change (f x∈closedEndBranch C i) ↔ f x∈closure (regionOf C i)
    rw [closedEndBranch_eq_original_relative_closure]
    exact and_iff_left x.property
  have hreg:closure (interior K)=K:=by
    rw [hK,←hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous,
      ←hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous,region_regular C i]
  have hfront:frontier (closure (regionOf C i))=surface C i:=by
    rw [frontier,closure_closure,region_regular C i]
    have hs:=surface_ambient_region_frontier C i
    rw [frontier,(regionOf_open C i).interior_eq] at hs
    exact hs
  have hfr:frontier K=range (ContinuousMap.inclusion hSV):=by
    rw [hK,←hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,hfront]
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩:=hx
      have hxy:y=x.val:=(coordinateChart_open p).injective he
      exact ⟨⟨x.val,hxy ▸ hy⟩,rfl⟩
    · rintro ⟨s,rfl⟩
      exact ⟨s.val,s.property,rfl⟩
  exact OpenRootExtension.produce V U S hside.ambient_open hside.inside hside.root_inside c hreg hfr

end RauzyN4.OriginalRootExtension

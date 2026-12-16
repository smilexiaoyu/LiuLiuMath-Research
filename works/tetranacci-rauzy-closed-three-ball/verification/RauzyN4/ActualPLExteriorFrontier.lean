import RauzyN4.BoundaryExteriorRegion
import RauzyN4.EmbeddedPLCoreCollar

/-! Unconditional actual PL-core frontier theorem. A collar, its orientation,
connected interior and all component identifications are produced internally. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.ThreeManifold
namespace RauzyN4.ActualPLExteriorFrontier
open EmbeddedPLCoreCollar WholeCollarBoundaryComponents BoundaryExteriorRegion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]

theorem boundaryPiece_eq_actual_complex
    (B:Geometry.SimplicialComplex ℝ E) (f:E → X) (i:ConnectedComponents B.space) :
    boundaryPiece (e:=fun s:B.space => f s.val) i=f '' (connectedComponentComplex B i).space := by
  have hpre : (ConnectedComponents.mk : B.space → ConnectedComponents B.space) ⁻¹' {i}=
      connectedComponent (representative i) := by
    have hr : ConnectedComponents.mk (representative i)=i := Classical.choose_spec (ConnectedComponents.surjective_coe i)
    calc
      (ConnectedComponents.mk : B.space → ConnectedComponents B.space) ⁻¹' {i}=
          (ConnectedComponents.mk : B.space → ConnectedComponents B.space) ⁻¹' {ConnectedComponents.mk (representative i)} := by rw [hr]
      _ = connectedComponent (representative i) := connectedComponents_preimage_singleton
  rw [connectedComponentComplex_space,hpre,Set.image_image]
  rfl

/-- Each whole ambient component has a UNIQUE actual original boundary
component as its exact frontier. No arbitrary surface homeomorphism is used. -/
theorem actual_frontier_unique_component
    (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (hconn:IsConnected N.space) (f:E → X) (hf:IsOpenEmbedding f)
    {x:X} (hx:x∉f '' N.space) :
    ∃!i:ConnectedComponents (boundaryComplex 3 N).space,
      frontier (connectedComponentIn (f '' N.space)ᶜ x)=
        f '' (connectedComponentComplex (boundaryComplex 3 N) i).space := by
  let B:=boundaryComplex 3 N
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  letI : CompactSpace B.space := isCompact_iff_compactSpace.mp (isPolyhedron_space B).isCompact
  letI : LocallyConnectedSpace B.space := locallyConnectedSpace_space B
  have hr:=image_regular f hf N.space (isPolyhedron_space N).isCompact
    (ActualTerminalBoundaryCollar.closure_interior_carrier N hN hdim)
  have hc:IsConnected (interior (f '' N.space)) := by
    rw [←image_interior f hf]
    exact (interior_connected N hN hdim hconn).image _ hf.continuous.continuousOn
  obtain ⟨d,hs⟩:=exists_embedded_outward_collar N hN hdim f hf
  have hfr:range (fun s:B.space => f s.val)=frontier (f '' N.space) := by
    rw [image_frontier f hf N.space (isPolyhedron_space N).isCompact,
      frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
    ext y
    constructor
    · rintro ⟨s,rfl⟩;exact ⟨s.val,s.property,rfl⟩
    · rintro ⟨s,hs,rfl⟩;exact ⟨⟨s,hs⟩,rfl⟩
  obtain ⟨i,hi,hu⟩ := every_exterior_frontier_unique d (f '' N.space) hr hc hfr hs hx
  refine ⟨i,hi.trans (boundaryPiece_eq_actual_complex B f i),?_⟩
  intro j hj
  apply hu j
  exact hj.trans (boundaryPiece_eq_actual_complex B f j).symm

theorem actual_component_eq_of_frontier_eq
    (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (hconn:IsConnected N.space) (f:E → X) (hf:IsOpenEmbedding f)
    {x y:X} (hx:x∉f '' N.space) (hy:y∉f '' N.space)
    (he:frontier (connectedComponentIn (f '' N.space)ᶜ x)=
      frontier (connectedComponentIn (f '' N.space)ᶜ y)) :
    connectedComponentIn (f '' N.space)ᶜ x=connectedComponentIn (f '' N.space)ᶜ y := by
  let B:=boundaryComplex 3 N
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  letI : CompactSpace B.space := isCompact_iff_compactSpace.mp (isPolyhedron_space B).isCompact
  letI : LocallyConnectedSpace B.space := locallyConnectedSpace_space B
  have hr:=image_regular f hf N.space (isPolyhedron_space N).isCompact
    (ActualTerminalBoundaryCollar.closure_interior_carrier N hN hdim)
  have hc:IsConnected (interior (f '' N.space)) := by
    rw [←image_interior f hf]
    exact (interior_connected N hN hdim hconn).image _ hf.continuous.continuousOn
  obtain ⟨d,hs⟩:=exists_embedded_outward_collar N hN hdim f hf
  have hfr:range (fun s:B.space => f s.val)=frontier (f '' N.space) := by
    rw [image_frontier f hf N.space (isPolyhedron_space N).isCompact,
      frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
    ext z
    constructor
    · rintro ⟨s,rfl⟩;exact ⟨s.val,s.property,rfl⟩
    · rintro ⟨s,hs,rfl⟩;exact ⟨⟨s,hs⟩,rfl⟩
  exact component_eq_of_frontier_eq d (f '' N.space) hr hc hfr hs hx hy he

theorem actual_frontier_is_closed_connected_surface
    (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (hconn:IsConnected N.space) (f:E → X) (hf:IsOpenEmbedding f)
    {x:X} (hx:x∉f '' N.space) :
    ∃L:Geometry.SimplicialComplex ℝ E,L.faces.Finite ∧ IsCombinatorialManifold 2 L ∧
      IsConnected L.space ∧ frontier (connectedComponentIn (f '' N.space)ᶜ x)=f '' L.space := by
  obtain ⟨i,hi,_⟩:=actual_frontier_unique_component N hN hdim hconn f hf hx
  let B:=boundaryComplex 3 N
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  exact ⟨connectedComponentComplex B i,connectedComponentComplex_faces_finite B i,
    (isCombinatorialManifold_boundaryComplex N hN).connectedComponentComplex i,
    isConnected_connectedComponentComplex_space B i,hi⟩

/-- Conversely every actual boundary component is the exact frontier of
an actual exterior component. The positive collar point is produced internally. -/
theorem every_boundary_has_exterior_component
    (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (hconn:IsConnected N.space) (f:E → X) (hf:IsOpenEmbedding f)
    (j:ConnectedComponents (boundaryComplex 3 N).space) :
    ∃x:X,x∉f '' N.space ∧
      frontier (connectedComponentIn (f '' N.space)ᶜ x)=
        f '' (connectedComponentComplex (boundaryComplex 3 N) j).space := by
  let B:=boundaryComplex 3 N
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  letI : CompactSpace B.space := isCompact_iff_compactSpace.mp (isPolyhedron_space B).isCompact
  letI : LocallyConnectedSpace B.space := locallyConnectedSpace_space B
  have hr:=image_regular f hf N.space (isPolyhedron_space N).isCompact
    (ActualTerminalBoundaryCollar.closure_interior_carrier N hN hdim)
  have hc:IsConnected (interior (f '' N.space)) := by
    rw [←image_interior f hf]
    exact (interior_connected N hN hdim hconn).image _ hf.continuous.continuousOn
  obtain ⟨d,hs⟩:=exists_embedded_outward_collar N hN hdim f hf
  have hfr:range (fun s:B.space => f s.val)=frontier (f '' N.space) := by
    rw [image_frontier f hf N.space (isPolyhedron_space N).isCompact,
      frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
    ext y
    constructor
    · rintro ⟨s,rfl⟩;exact ⟨s.val,s.property,rfl⟩
    · rintro ⟨s,hs,rfl⟩;exact ⟨⟨s,hs⟩,rfl⟩
  refine ⟨d.toFun (representative j,1),?_,?_⟩
  · intro hin
    have hbad: (1:ℝ)≤0:=(hs _).mp hin
    norm_num at hbad
  · exact (region_frontier d (f '' N.space) hr hc hfr hs j).trans
      (boundaryPiece_eq_actual_complex B f j)

end RauzyN4.ActualPLExteriorFrontier

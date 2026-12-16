import RauzyN4.CavityHull
import RauzyN4.OriginalCompactLayersCertified

/-! Canonical cavity filling of the actual original PL end cores.
Original domains, omitted-point charts, labels and retained surfaces do
not change. Compactness is not substituted for manifoldness. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCleanCoreGeometry
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFiniteTails OriginalSurfaceCoreExhaustion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates := Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

def filled (C:EndSurfaceCore O hO p) : Set SphereThree:=filledCore O C.carrier
def coordinates (C:EndSurfaceCore O hO p) : Set R3Coordinates:=coordinateChart p ⁻¹' filled C
def oldSurface (C:EndSurfaceCore O hO p) (i:Index O) :
    Geometry.SimplicialComplex ℝ R3Coordinates:=
  connectedComponentComplex (boundaryComplex 3 C.complex) (surfaceIndex C i)

instance oldSurfaceFinite (C:EndSurfaceCore O hO p) (i:Index O) :
    Finite (oldSurface C i).faces:=
  (connectedComponentComplex_faces_finite _ _).to_subtype

theorem filled_compact (C:EndSurfaceCore O hO p) : IsCompact (filled C) := by
  letI:=actualComplementFinite O hO
  exact OriginalFiniteTails.filled_compact O C.carrier (core_compact C)

theorem core_in_filled (C:EndSurfaceCore O hO p) : C.carrier⊆filled C := by
  letI:=actualComplementFinite O hO
  exact core_subset_filled O C.carrier

theorem filled_inside (C:EndSurfaceCore O hO p) : filled C⊆O := by
  letI:=actualComplementFinite O hO
  exact OriginalFiniteTails.filled_inside O C.carrier C.inside

theorem filled_regular (C:EndSurfaceCore O hO p) :
    closure (interior (filled C))=filled C := by
  have hreg:closure (interior C.carrier)=C.carrier:=
    EmbeddedPLCoreCollar.image_regular (coordinateChart p) (coordinateChart_open p)
      C.complex.space (isPolyhedron_space C.complex).isCompact
      (ActualTerminalBoundaryCollar.closure_interior_carrier C.complex C.manifold (by simp [R3Coordinates]))
  exact CavityHull.hull_regular C.carrier (fun i:Index O=>(representative O i).val)
    (core_compact C).isClosed hreg

theorem filled_connected (C:EndSurfaceCore O hO p) : IsConnected (filled C) :=
  CavityHull.hull_connected C.carrier (fun i:Index O=>(representative O i).val)
    (core_compact C).isClosed (C.connected.image _ (coordinateChart_open p).continuous.continuousOn)

theorem filled_frontier (C:EndSurfaceCore O hO p) :
    frontier (filled C)=⋃i:Index O,surface C i := by
  letI:=actualComplementFinite O hO
  have hf:=CavityHull.frontier_hull C.carrier (fun i:Index O=>(representative O i).val)
    (core_compact C).isClosed
  change frontier (filled C)=⋃i:Index O,frontier (OriginalFiniteTails.region O C.carrier i) at hf
  rw [hf]
  exact iUnion_congr (fun i=>surface_ambient_region_frontier C i)

theorem retained_region_exact (C:EndSurfaceCore O hO p) (i:Index O) :
    OriginalFiniteTails.region O (filled C) i=OriginalFiniteTails.region O C.carrier i := by
  letI:=actualComplementFinite O hO
  exact CavityHull.retained_component_unchanged C.carrier (fun j:Index O=>(representative O j).val)
    (fun j=>representative_outside_core O C.carrier C.inside j) i

theorem retained_tail_exact (C:EndSurfaceCore O hO p) (i:Index O) :
    tail O (filled C) i=tail O C.carrier i := by
  unfold tail
  rw [retained_region_exact]

theorem filled_idempotent (C:EndSurfaceCore O hO p) :
    filledCore O (filled C)=filled C := by
  letI:=actualComplementFinite O hO
  exact CavityHull.hull_idempotent C.carrier (fun j:Index O=>(representative O j).val)
    (fun j=>representative_outside_core O C.carrier C.inside j)

theorem coordinate_image (C:EndSurfaceCore O hO p) (hp:p∉O) :
    coordinateChart p '' coordinates C=filled C := by
  apply Set.image_preimage_eq_of_subset
  intro x hx
  obtain ⟨y,hy⟩:=domain_subset_range O p hp (filled_inside C hx)
  exact ⟨stableChart y,by simpa only [coordinateChart,Function.comp_apply,stableChart.symm_apply_apply] using hy⟩

theorem coordinate_compact (C:EndSurfaceCore O hO p) (hp:p∉O) : IsCompact (coordinates C) := by
  apply (coordinateChart_open p).isEmbedding.isInducing.isCompact_preimage' (filled_compact C)
  rw [←coordinate_image C hp]
  exact image_subset_range _ _

theorem coordinate_regular (C:EndSurfaceCore O hO p) :
    closure (interior (coordinates C))=coordinates C := by
  have hf:=coordinateChart_open p
  change closure (interior ((coordinateChart p) ⁻¹' filled C))=(coordinateChart p) ⁻¹' filled C
  rw [←hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous,
    ←hf.isOpenMap.preimage_closure_eq_closure_preimage hf.continuous,filled_regular C]

theorem coordinate_frontier (C:EndSurfaceCore O hO p) :
    frontier (coordinates C)=⋃i:Index O,(oldSurface C i).space := by
  have hf:=coordinateChart_open p
  change frontier ((coordinateChart p) ⁻¹' filled C)=_
  rw [←hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,filled_frontier,preimage_iUnion]
  apply iUnion_congr
  intro i
  exact preimage_image_eq _ hf.injective

theorem coordinate_connected (C:EndSurfaceCore O hO p) (hp:p∉O) : IsConnected (coordinates C) := by
  have h:IsConnected (coordinateChart p '' coordinates C):=(coordinate_image C hp).symm ▸ filled_connected C
  exact ⟨Set.image_nonempty.mp h.nonempty,
    (coordinateChart_open p).isEmbedding.isInducing.isPreconnected_image.mp h.isPreconnected⟩

theorem oldSurface_manifold (C:EndSurfaceCore O hO p) (i:Index O) :
    IsCombinatorialManifold 2 (oldSurface C i) :=
  (isCombinatorialManifold_boundaryComplex C.complex C.manifold).connectedComponentComplex _

theorem oldSurface_connected (C:EndSurfaceCore O hO p) (i:Index O) :
    IsConnected (oldSurface C i).space := isConnected_connectedComponentComplex_space _ _

theorem oldSurface_disjoint (C:EndSurfaceCore O hO p) :
    Pairwise fun i j=>Disjoint (oldSurface C i).space (oldSurface C j).space := by
  intro i j hij
  exact pairwise_disjoint_connectedComponentComplex_space _ ((surfaceIndex_injective C).ne hij)

end RauzyN4.OriginalCleanCoreGeometry

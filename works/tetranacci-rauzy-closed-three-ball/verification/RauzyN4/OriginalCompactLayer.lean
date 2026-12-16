import RauzyN4.NestedRegionLayer
import RauzyN4.OriginalRegionLayerGeometry
import RauzyN4.OriginalRegionOppositeSide

/-! A literal compact layer between ANY two strictly nested original
end-surface cores with the SAME original complement label. Both original
surfaces are its entire boundary. No genus stability or product is assumed. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalCompactLayer
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFiniteTails OriginalSurfaceCoreExhaustion
open OriginalIncompressibleEndSurfaces OriginalSelectedEndNesting
open OriginalRegionLayerGeometry OriginalRegionOppositeSide
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

def carrier (C D:EndSurfaceCore O hO p) (i:Index O) : Set SphereThree :=
  NestedRegionLayer.layer (regionOf C i) (regionOf D i)

theorem isClosed_carrier (C D:EndSurfaceCore O hO p) (i:Index O) : IsClosed (carrier C D i) :=
  NestedRegionLayer.layer_closed _ _ (regionOf_open D i)

theorem isCompact_carrier (C D:EndSurfaceCore O hO p) (i:Index O) : IsCompact (carrier C D i) :=
  (isClosed_carrier C D i).isCompact

theorem carrier_inside_original (C D:EndSurfaceCore O hO p) (i:Index O) : carrier C D i⊆O := by
  letI := actualComplementFinite O hO
  intro x hx
  by_contra hxo
  have hxi: x∈OriginalComplementComponents.piece O i :=
    (closure_complement_label C i).subset ⟨hx.1,hxo⟩
  exact hx.2 (piece_in_region O D.carrier D.inside i hxi)

theorem carrier_in_earlier_branch (C D:EndSurfaceCore O hO p) (i:Index O) :
    carrier C D i⊆closedEndBranch C i := by
  letI := actualComplementFinite O hO
  rw [closedEndBranch_eq_original_relative_closure]
  intro x hx
  exact ⟨hx.1,carrier_inside_original C D i hx⟩

theorem earlier_surface_subset (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) : surface C i⊆carrier C D i := by
  letI := actualComplementFinite O hO
  intro x hx
  refine ⟨frontier_subset_closure ((surface_ambient_region_frontier C i).symm.subset hx),?_⟩
  intro hd
  have hxc : x∈C.carrier:=surface_subset_core C i hx
  exact connectedComponentIn_subset _ _ hd (interior_subset (hCD hxc))

theorem later_surface_subset (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) : surface D i⊆carrier C D i := by
  letI := actualComplementFinite O hO
  intro x hx
  have hfr: x∈frontier (regionOf D i):=(surface_ambient_region_frontier D i).symm.subset hx
  exact ⟨subset_closure ((later_surface_in_same_original_tail C D hCD i hx).1),
    fun hd=>hfr.2 ((regionOf_open D i).interior_eq.symm ▸ hd)⟩

theorem carrier_regular (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    closure (interior (carrier C D i))=carrier C D i :=
  NestedRegionLayer.layer_regular _ _ (regionOf_open C i) (regionOf_open D i)
    (region_regular C i) (region_regular D i) (later_ambient_closure_inside C D hCD i)

theorem carrier_interior (C D:EndSurfaceCore O hO p) (i:Index O) :
    interior (carrier C D i)=regionOf C i \ closure (regionOf D i) :=
  NestedRegionLayer.layer_interior _ _ (region_regular C i)

/-- Exact TWO original surface carriers, with no extra cavity boundaries. -/
theorem carrier_frontier (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    frontier (carrier C D i)=surface C i∪surface D i := by
  letI := actualComplementFinite O hO
  change frontier (NestedRegionLayer.layer _ _)=_
  rw [NestedRegionLayer.layer_frontier _ _ (regionOf_open C i) (regionOf_open D i)
    (region_regular C i) (later_ambient_closure_inside C D hCD i),
    surface_ambient_region_frontier,surface_ambient_region_frontier]

theorem surfaces_disjoint (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) : Disjoint (surface C i) (surface D i) := by
  letI := actualComplementFinite O hO
  rw [←surface_ambient_region_frontier C i,←surface_ambient_region_frontier D i]
  exact NestedRegionLayer.layer_frontiers_disjoint _ _ (regionOf_open C i)
    (later_ambient_closure_inside C D hCD i)

theorem interior_pathConnected (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) : IsPathConnected (interior (carrier C D i)) := by
  letI := actualComplementFinite O hO
  have hne:(carrier C D i).Nonempty := (surface_nonempty C i).mono (earlier_surface_subset C D hCD i)
  have hint:(interior (carrier C D i)).Nonempty:=closure_nonempty_iff.mp
    ((carrier_regular C D hCD i).symm ▸ hne)
  have hAc:IsPathConnected (regionOf C i):=(regionOf_open C i).isConnected_iff_isPathConnected.mp
    (region_connected O C.carrier C.inside i)
  exact NestedRegionLayer.layer_interior_pathConnected _ _ (regionOf_open C i) hAc
    (original_opposite_side_pathConnected D i) (region_regular C i)
    (later_ambient_closure_inside C D hCD i) ((carrier_interior C D i) ▸ hint)

theorem carrier_connected (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) : IsConnected (carrier C D i) := by
  letI := actualComplementFinite O hO
  rw [←carrier_regular C D hCD i]
  exact (interior_pathConnected C D hCD i).isConnected.closure

/-- The genuine end branch decomposes into this layer and the next genuine
branch; their overlap is exactly the later original surface. -/
theorem branch_decomposition (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    closedEndBranch C i=carrier C D i∪closedEndBranch D i := by
  letI := actualComplementFinite O hO
  rw [closedEndBranch_eq_original_relative_closure,closedEndBranch_eq_original_relative_closure]
  ext x
  constructor
  · rintro ⟨hx,ho⟩
    by_cases hd:x∈regionOf D i
    · exact Or.inr ⟨subset_closure hd,ho⟩
    · exact Or.inl ⟨hx,hd⟩
  · rintro (hw|⟨hd,ho⟩)
    · exact ⟨hw.1,carrier_inside_original C D i hw⟩
    · exact ⟨subset_closure (later_ambient_closure_inside C D hCD i hd),ho⟩

theorem branch_overlap (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    carrier C D i∩closedEndBranch D i=surface D i := by
  letI := actualComplementFinite O hO
  rw [closedEndBranch_eq_original_relative_closure]
  ext x
  constructor
  · rintro ⟨hw,hd,ho⟩
    exact (surface_ambient_region_frontier D i).subset ⟨hd,fun hint=>hw.2 (interior_subset hint)⟩
  · intro hx
    exact ⟨later_surface_subset C D hCD i hx,frontier_subset_closure
      ((surface_ambient_region_frontier D i).symm.subset hx),D.inside (surface_subset_core D i hx)⟩

end RauzyN4.OriginalCompactLayer

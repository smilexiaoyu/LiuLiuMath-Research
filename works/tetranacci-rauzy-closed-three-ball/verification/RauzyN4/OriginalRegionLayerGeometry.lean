import RauzyN4.OriginalEndSurfaceCertified

/-! Extra exact properties of the already accepted original regions.
The whole ambient closure nests strictly, and its intersection with the
original complement is the same original connected-component label. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalRegionLayerGeometry
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore
open OriginalComplementComponents OriginalFiniteTails OriginalSurfaceCoreExhaustion
open OriginalIncompressibleEndSurfaces OriginalSelectedEndNesting
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : DecidableEq R3Coordinates := Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
variable {O:Set SphereThree} {hO:ControlledDomain O} {p:SphereThree}

abbrev regionOf (C:EndSurfaceCore O hO p) (i:Index O) : Set SphereThree :=
  OriginalFiniteTails.region O C.carrier i

theorem regionOf_open (C:EndSurfaceCore O hO p) (i:Index O) : IsOpen (regionOf C i) := by
  letI := actualComplementFinite O hO
  exact OriginalFiniteTails.region_open O C.carrier (core_compact C) i

theorem region_closure (C:EndSurfaceCore O hO p) (i:Index O) :
    closure (regionOf C i)=regionOf C i∪surface C i := by
  letI := actualComplementFinite O hO
  rw [closure_eq_self_union_frontier,surface_ambient_region_frontier]

theorem region_complement_label (C:EndSurfaceCore O hO p) (i:Index O) :
    regionOf C i∩Oᶜ=OriginalComplementComponents.piece O i := by
  letI := actualComplementFinite O hO
  letI:=actualComplementFinite O hO
  ext x
  constructor
  · rintro ⟨hx,ho⟩
    obtain ⟨j,hj⟩:=mem_iUnion.mp ((pieces_cover O).symm.subset ho)
    have hxj:=piece_in_region O C.carrier C.inside j hj
    have he:j=i:=by
      by_contra hn
      exact disjoint_left.mp (regions_disjoint O hO.open_domain C.carrier C.inside
        (originalBase O hO) C.contains_separator hn) hxj hx
    exact he ▸ hj
  · intro hx
    exact ⟨piece_in_region O C.carrier C.inside i hx,piece_subset_complement O i hx⟩

theorem closure_complement_label (C:EndSurfaceCore O hO p) (i:Index O) :
    closure (regionOf C i)∩Oᶜ=OriginalComplementComponents.piece O i := by
  letI := actualComplementFinite O hO
  ext x
  constructor
  · rintro ⟨hx,ho⟩
    rw [region_closure] at hx
    rcases hx with hx|hx
    · exact (region_complement_label C i).subset ⟨hx,ho⟩
    · exact False.elim (ho (C.inside (surface_subset_core C i hx)))
  · intro hx
    have h: x∈regionOf C i∩Oᶜ:=(region_complement_label C i).symm.subset hx
    exact ⟨subset_closure h.1,h.2⟩

theorem later_ambient_closure_inside (C D:EndSurfaceCore O hO p)
    (hCD:C.carrier⊆interior D.carrier) (i:Index O) :
    closure (regionOf D i)⊆regionOf C i := by
  letI := actualComplementFinite O hO
  rw [region_closure]
  apply union_subset
  · exact OriginalEndResolution.region_antitone O (hCD.trans interior_subset) i
  · exact (later_surface_in_same_original_tail C D hCD i).trans inter_subset_left

theorem region_regular (C:EndSurfaceCore O hO p) (i:Index O) :
    interior (closure (regionOf C i))=regionOf C i := by
  letI := actualComplementFinite O hO
  have hreg:closure (interior C.carrier)=C.carrier:=
    EmbeddedPLCoreCollar.image_regular (coordinateChart p) (coordinateChart_open p)
      C.complex.space (isPolyhedron_space C.complex).isCompact
      (ActualTerminalBoundaryCollar.closure_interior_carrier C.complex C.manifold (by simp [R3Coordinates]))
  have hsubset:regionOf C i⊆C.carrierᶜ:=connectedComponentIn_subset _ _
  have hb:interior (closure C.carrierᶜ)=C.carrierᶜ := by
    rw [closure_compl,interior_compl,hreg]
  apply Subset.antisymm
  · intro x hx
    have hxout:x∈C.carrierᶜ:=hb.subset (interior_mono (closure_mono hsubset) hx)
    exact OriginalUnfilledTails.component_closed_inside_domain C.carrierᶜ
      (representative_outside_core O C.carrier C.inside i) hxout (interior_subset hx)
  · exact interior_maximal subset_closure (regionOf_open C i)

end RauzyN4.OriginalRegionLayerGeometry

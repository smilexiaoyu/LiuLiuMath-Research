import RauzyN4.RelativeCavityCleanComplement
import RauzyN4.OriginalClosedSideGeometry
import DifferentialGeometry.Topology.Manifold.PuncturedConnected

/-! A saturated actual original interlayer has a single actual tail
complement. This includes the end containing the omitted chart point:
puncturing an open connected three-manifold does not disconnect it. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalSaturatedEndComplement
open SphericalCoreDomains OriginalFiniteEnds OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalRelativeLayerSource OriginalIncompressibleEndSurfaces
open OriginalRegionLayerGeometry OriginalClosedSideGeometry
open RelativeCavityCleanComplement
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

theorem coordinateChart_range (p : SphereThree) :
    range (coordinateChart p) = ({p}ᶜ : Set SphereThree) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (chartMap_range p).subset ⟨stableChart.symm y, rfl⟩
  · intro hx
    obtain ⟨y, hy⟩ := (chartMap_range p).symm.subset hx
    refine ⟨stableChart y, ?_⟩
    simpa only [coordinateChart, Function.comp_apply, stableChart.symm_apply_apply] using hy

theorem punctured_open_connected (R : Set SphereThree)
    (hR : IsOpen R) (hc : IsConnected R) (p : SphereThree) :
    IsConnected (R \ {p}) := by
  by_cases hp : p ∈ R
  · let V : TopologicalSpace.Opens SphereThree := ⟨R, hR⟩
    letI : ConnectedSpace V := Subtype.connectedSpace hc
    let q : V := ⟨p, hp⟩
    have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank]
      norm_num
    have hpun : IsPathConnected ({q}ᶜ : Set V) :=
      ChartedSpace.isPathConnected_compl_singleton
        (E := EuclideanSpace ℝ (Fin 3)) hdim q
    have he : (Subtype.val : V → SphereThree) '' ({q}ᶜ : Set V) = R \ {p} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z.property, ?_⟩
        intro he
        exact hz (Subtype.ext (Set.mem_singleton_iff.mp he))
      · rintro ⟨hx, hn⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        intro he
        exact hn (congrArg (fun z : V => (z : SphereThree))
          (Set.mem_singleton_iff.mp he))
    rw [← he]
    exact (hpun.image continuous_subtype_val).isConnected
  · have he : R \ {p} = R := by
      ext x
      constructor
      · exact fun hx => hx.1
      · intro hx
        exact ⟨hx, fun he => hp ((Set.mem_singleton_iff.mp he) ▸ hx)⟩
    rwa [he]

/-- Connectedness in the fixed omitted-point chart, including when the
omitted point belongs to the selected region. -/
theorem coordinate_preimage_open_connected (R : Set SphereThree)
    (hR : IsOpen R) (hc : IsConnected R) (p : SphereThree) :
    IsConnected (coordinateChart p ⁻¹' R) := by
  have hpun := punctured_open_connected R hR hc p
  have hr : R \ {p} ⊆ range (coordinateChart p) := by
    intro x hx
    exact (coordinateChart_range p).symm.subset hx.2
  have hpre := hpun.preimage_of_isOpenMap
    (coordinateChart_open p).injective (coordinateChart_open p).isOpenMap hr
  have he : coordinateChart p ⁻¹' (R \ {p}) = coordinateChart p ⁻¹' R := by
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, (coordinateChart_range p).subset ⟨x, rfl⟩⟩
  rwa [he] at hpre

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

def coordinateRegion (C : EndSurfaceCore O hO p) (i : Index O) : Set R3Coordinates :=
  coordinateChart p ⁻¹' regionOf C i

theorem coordinateRegion_open (C : EndSurfaceCore O hO p) (i : Index O) :
    IsOpen (coordinateRegion C i) :=
  (regionOf_open C i).preimage (coordinateChart_open p).continuous

theorem coordinateRegion_connected (C : EndSurfaceCore O hO p) (i : Index O) :
    IsConnected (coordinateRegion C i) := by
  letI := actualComplementFinite O hO
  exact coordinate_preimage_open_connected (regionOf C i) (regionOf_open C i)
    (OriginalFiniteTails.region_connected O C.carrier C.inside i) p

theorem coordinateRegion_closure (C : EndSurfaceCore O hO p) (i : Index O) :
    closure (coordinateRegion C i) = coordinateChart p ⁻¹' closure (regionOf C i) :=
  ((coordinateChart_open p).isOpenMap.preimage_closure_eq_closure_preimage
    (coordinateChart_open p).continuous (regionOf C i)).symm

theorem coordinateRegion_frontier (C : EndSurfaceCore O hO p) (i : Index O) :
    frontier (coordinateRegion C i) = rootCoordinates C i := by
  change frontier (coordinateChart p ⁻¹' regionOf C i) = _
  rw [← (coordinateChart_open p).isOpenMap.preimage_frontier_eq_frontier_preimage
    (coordinateChart_open p).continuous, surface_ambient_region_frontier]
  change coordinateChart p ⁻¹' (coordinateChart p '' rootCoordinates C i) = _
  exact Set.preimage_image_eq _ (coordinateChart_open p).injective

theorem coordinateCarrier_eq_regions (C D : EndSurfaceCore O hO p) (i : Index O) :
    coordinateCarrier C D i = closure (coordinateRegion C i) \ coordinateRegion D i := by
  rw [coordinateRegion_closure]
  rfl

theorem endCoordinates_eq_regions (C : EndSurfaceCore O hO p) (i : Index O) :
    endCoordinates C i = closure (coordinateRegion C i) ∩ ambientCoordinates O p := by
  rw [coordinateRegion_closure]
  change coordinateChart p ⁻¹' closedEndBranch C i = _
  rw [closedEndBranch_eq_original_relative_closure]
  rfl

theorem coordinateRegion_mono (C D : EndSurfaceCore O hO p)
    (hCD : C.carrier ⊆ interior D.carrier) (i : Index O) :
    coordinateRegion D i ⊆ coordinateRegion C i := by
  intro x hx
  exact later_ambient_closure_inside C D hCD i (subset_closure hx)

theorem coordinate_late_tail_nonempty (D : EndSurfaceCore O hO p)
    (hp : p ∉ O) (i : Index O) :
    (coordinateRegion D i ∩ ambientCoordinates O p).Nonempty := by
  letI := actualComplementFinite O hO
  have hc := OriginalFiniteTails.tail_pathConnected O hO.open_domain
    hO.path_connected.isConnected D.carrier (core_compact D) D.inside
    (originalBase O hO) D.contains_separator i
  obtain ⟨x, hx⟩ := hc.nonempty
  have hr : x ∈ range (coordinateChart p) :=
    (coordinateChart_range p).symm.subset (fun he => hp (he ▸ hx.2))
  obtain ⟨y, rfl⟩ := hr
  exact ⟨y, hx.1, hx.2⟩

/-- Exact formula in the SAME coordinate domain and SAME original end.
The saturated support is the specific late stage at which it was filled. -/
theorem coordinate_complement_eq
    (C D : EndSurfaceCore O hO p) (hCD : C.carrier ⊆ interior D.carrier)
    (i : Index O) (A : Set R3Coordinates)
    (hroot : rootCoordinates C i ⊆ A) (hAW : A ⊆ coordinateCarrier C D i)
    (hsat : RelativeCavityHull.filled (coordinateCarrier C D i) A = A)
    {y : R3Coordinates} (hy : y ∈ coordinateRegion D i ∩ ambientCoordinates O p) :
    endCoordinates C i \ A = connectedComponentIn Aᶜ y ∩ ambientCoordinates O p := by
  rw [endCoordinates_eq_regions]
  apply saturated_end_complement_eq
    (ambientCoordinates O p) (coordinateRegion C i) (coordinateRegion D i) A
    (coordinateRegion_open C i) (coordinateRegion_connected D i).isPreconnected
    (coordinateRegion_mono C D hCD i)
  · rwa [coordinateRegion_frontier]
  · rwa [← coordinateCarrier_eq_regions]
  · rwa [← coordinateCarrier_eq_regions]
  · exact hy

/-- One actual path connected tail remains after filling every cavity
inside the produced original compact support. -/
theorem coordinate_complement_pathConnected
    (C D : EndSurfaceCore O hO p) (hp : p ∉ O)
    (hCD : C.carrier ⊆ interior D.carrier) (i : Index O)
    (A : Set R3Coordinates) (hA : IsClosed A)
    (hroot : rootCoordinates C i ⊆ A) (hAW : A ⊆ coordinateCarrier C D i)
    (hsat : RelativeCavityHull.filled (coordinateCarrier C D i) A = A) :
    IsPathConnected (endCoordinates C i \ A) := by
  have hAU : A ⊆ ambientCoordinates O p := by
    intro x hx
    exact carrier_inside_original C D i (hAW hx)
  rw [endCoordinates_eq_regions]
  apply saturated_end_complement_pathConnected
    (ambientCoordinates O p) (coordinateRegion C i) (coordinateRegion D i) A
    (hO.open_domain.preimage (coordinateChart_open p).continuous)
    (coordinate_preimage_open_connected O hO.open_domain hO.path_connected.isConnected p)
    (coordinateRegion_open C i) (coordinateRegion_connected D i).isPreconnected
    (coordinateRegion_mono C D hCD i)
  · rwa [coordinateRegion_frontier]
  · exact hA
  · exact hAU
  · rwa [← coordinateCarrier_eq_regions]
  · rwa [← coordinateCarrier_eq_regions]
  · exact coordinate_late_tail_nonempty D hp i

/-- Literal original-space complement, not merely an auxiliary
homeomorphic model. -/
theorem original_complement_pathConnected
    (C D : EndSurfaceCore O hO p) (hp : p ∉ O)
    (hCD : C.carrier ⊆ interior D.carrier) (i : Index O)
    (A : Set R3Coordinates) (hA : IsClosed A)
    (hroot : rootCoordinates C i ⊆ A) (hAW : A ⊆ coordinateCarrier C D i)
    (hsat : RelativeCavityHull.filled (coordinateCarrier C D i) A = A) :
    IsPathConnected (closedEndBranch C i \ (coordinateChart p '' A)) := by
  have hc := coordinate_complement_pathConnected C D hp hCD i A hA hroot hAW hsat
  have he : coordinateChart p '' (endCoordinates C i \ A) =
      closedEndBranch C i \ (coordinateChart p '' A) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hy.1, ?_⟩
      rintro ⟨z, hz, he⟩
      exact hy.2 ((coordinateChart_open p).injective he ▸ hz)
    · rintro ⟨hx, hn⟩
      obtain ⟨y, hy, rfl⟩ := (end_image C hp i).symm.subset hx
      exact ⟨y, ⟨hy, fun ha => hn ⟨y, ha, rfl⟩⟩, rfl⟩
  rw [← he]
  exact hc.image (coordinateChart_open p).continuous

end RauzyN4.OriginalSaturatedEndComplement

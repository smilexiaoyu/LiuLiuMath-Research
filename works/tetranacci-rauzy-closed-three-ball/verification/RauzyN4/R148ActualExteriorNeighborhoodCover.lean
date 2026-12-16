import RauzyN4.R148ActualExteriorIncidentConnectivity
import RauzyN4.R148ExteriorM0Gluing

/-! The actual finite incident family covers a whole exterior neighborhood.

The integer-coordinate embedding `latticeVec : Z4 → R4` is closed.  Because
its domain is discrete, every subset of lattice positions has closed image.
Adding the compact original tile therefore gives a closed union for every
chosen subfamily of lattice tiles.  Apply this to all A3 tiles missing the
center: their closed union misses the center and hence misses a small ball.
The original all-point lattice coverage then puts every nearby exterior
point into an actual noncentral incident source.

Together with the actual incident root routes and the analytic portal
gluing, this proves exterior M0 from original interior M0 alone.  No disk,
local homology, representative-prefix, or additional local-finiteness
hypothesis is used.
-/
noncomputable section
open Set Pointwise Filter Topology
open scoped Classical
namespace RauzyN4.R148ActualExteriorNeighborhoodCover
open OriginalStopping R148ActualSingletonIncidence
open R148ActualExteriorIncidentConnectivity R148ExteriorM0Gluing
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem latticeVec_isClosedEmbedding : Topology.IsClosedEmbedding latticeVec := by
  exact Topology.IsClosedEmbedding.piMap
    (fun _ : Fin 4 => Int.isClosedEmbedding_coe_real)

/-- The complete union indexed by an arbitrary set of integer positions. -/
def latticeTileUnion (S : Set Z4) : Set R4 := originalTile + latticeVec '' S

theorem latticeTileUnion_isClosed (S : Set Z4) : IsClosed (latticeTileUnion S) :=
  (latticeVec_isClosedEmbedding.isClosedMap S (isClosed_discrete S)).add_left_of_isCompact
    originalTile_isCompact

theorem mem_latticeTileUnion_iff (S : Set Z4) (y : R4) :
    y ∈ latticeTileUnion S ↔ ∃ q ∈ S, y ∈ translatedTile q := by
  constructor
  · rintro ⟨z, hz, l, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, by simpa [translatedTile] using hz⟩
  · rintro ⟨q, hq, hy⟩
    exact ⟨y-latticeVec q, hy, latticeVec q, ⟨q, hq, rfl⟩, sub_add_cancel y _⟩

/-- No source alias is lost: every A3 tile containing any point of the
small ball already contains its center. -/
theorem all_sources_near_point (x : stablePlane) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : stablePlane, dist y x < δ →
      ∀ q : Z4, IsA3 q → y ∈ planeTranslate q → x ∈ planeTranslate q := by
  let S : Set Z4 := {q | IsA3 q ∧ (x : R4) ∉ translatedTile q}
  let A : Set R4 := latticeTileUnion S
  have hA : IsClosed A := latticeTileUnion_isClosed S
  have hxA : (x : R4) ∉ A := by
    intro hx
    obtain ⟨q, ⟨_hq, hmiss⟩, hhit⟩ := (mem_latticeTileUnion_iff S (x : R4)).mp hx
    exact hmiss hhit
  let U : Set stablePlane := (Subtype.val ⁻¹' A)ᶜ
  have hU : IsOpen U := (hA.preimage continuous_subtype_val).isOpen_compl
  have hxU : x ∈ U := hxA
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  refine ⟨δ, hδ, ?_⟩
  intro y hy q hq hyq
  by_contra hxq
  exact (hball hy) ((mem_latticeTileUnion_iff S (y : R4)).mpr
    ⟨q, ⟨hq, hxq⟩, hyq⟩)

/-- Nearby exterior points are covered by the exact finite set of actual
noncentral incident tiles, even when the points lie on neighboring seams. -/
theorem nearby_exterior_incident_cover
    {central : Z4} (hc : IsA3 central) {x : stablePlane}
    (hxc : x ∈ planeTranslate central) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y : stablePlane, y ∉ planeTranslate central → dist y x < δ →
        ∃ q ∈ incidentSources central (x : R4), y ∈ planeTranslate q := by
  obtain ⟨δ, hδ, hsource⟩ := all_sources_near_point x
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyd
  obtain ⟨q, hq, hyq⟩ := original_lattice_cover (y : R4) y.property
  have hqne : q ≠ central := by
    intro he
    subst q
    exact hy hyq
  exact ⟨q, (mem_incidentSources_iff (show actualIncident (x : R4) central from
    ⟨hc, hxc⟩)).mpr ⟨⟨hq, hsource y hyd q hq hyq⟩, hqne⟩, hyq⟩

/-- No incidence, portal, or cover premise remains: exterior merging at
every point of every complete central A3 tile follows from interior M0. -/
theorem actual_exteriorM0_of_interiorM0
    (hM0 : originalInteriorM0) {central : Z4} (hc : IsA3 central)
    (x : stablePlane) (hxc : x ∈ planeTranslate central) :
    exteriorM0At central x := by
  let C := incidentSources central (x : R4)
  have hi : actualIncident (x : R4) central := ⟨hc, hxc⟩
  apply exteriorM0At_of_finite_incident_cover hM0 hc C x
  · intro q hq
    exact ((mem_incidentSources_iff hi).mp hq).1.1
  · intro q hq
    exact ((mem_incidentSources_iff hi).mp hq).1.2
  · intro q hq
    exact ((mem_incidentSources_iff hi).mp hq).2.symm
  · intro q hq s hs
    change Relation.ReflTransGen (finiteRootEdge C) q s
    exact plane_finite_incident_source_route hc hxc hq hs
  · exact nearby_exterior_incident_cover hc hxc

/-- The exterior counterpart of `originalInteriorM0`, quantified on the
entire closed original tile and therefore in particular on its boundary. -/
def originalExteriorM0 : Prop :=
  ∀ x : stablePlane, x ∈ planeTranslate 0 → exteriorM0At 0 x

theorem originalExteriorM0_of_interiorM0 (hM0 : originalInteriorM0) :
    originalExteriorM0 := by
  intro x hx
  exact actual_exteriorM0_of_interiorM0 hM0 (by decide : IsA3 0) x hx

theorem original_boundary_exteriorM0_of_interiorM0
    (hM0 : originalInteriorM0) (x : stablePlane)
    (hx : x ∈ frontier (planeTranslate 0)) : exteriorM0At 0 x :=
  originalExteriorM0_of_interiorM0 hM0 x ((planeTranslate_isClosed 0).frontier_subset hx)

end RauzyN4.R148ActualExteriorNeighborhoodCover

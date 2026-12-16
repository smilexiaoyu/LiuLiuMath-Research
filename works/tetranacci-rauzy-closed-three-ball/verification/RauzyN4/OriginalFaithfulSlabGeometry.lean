import RauzyN4.OriginalFaithfulTailRegularity
import RauzyN4.OriginalOuterExhaustionGeometry
import RauzyN4.NestedRegionLayer

/-!
The literal compact region between two members of the SAME produced
faithful end system.  All complements and closures are first taken in O;
this removes the obsolete original root rather than leaving a spurious
surface in the region.  Both actual new surfaces are exactly its frontier.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalFaithfulTailCollar
open OriginalLayerPolyhedron OriginalRelativeLayerSource OriginalRegionLayerGeometry

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates := Classical.decEq _
local instance : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree

private theorem preconnected_of_closed_union {X : Type*} [TopologicalSpace X]
    {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q)
    (hc : IsPreconnected (P ∪ Q)) (hi : IsPreconnected (P ∩ Q)) :
    IsPreconnected P := by
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hP).mpr
  intro U V hU hV hcov hdis
  have oneSide (U V : Set X) (hU : IsClosed U) (hV : IsClosed V)
      (hcov : P ⊆ U ∪ V) (hdis : Disjoint U V) (hIU : P ∩ Q ⊆ U) :
      P ⊆ U ∨ P ⊆ V := by
    have hsep : Disjoint ((P ∩ U) ∪ Q) (P ∩ V) := by
      apply disjoint_left.mpr
      rintro x (hx | hx) hy
      · exact disjoint_left.mp hdis hx.2 hy.2
      · exact disjoint_left.mp hdis (hIU ⟨hy.1, hx⟩) hy.2
    have hcover : P ∪ Q ⊆ ((P ∩ U) ∪ Q) ∪ (P ∩ V) := by
      rintro x (hx | hx)
      · rcases hcov hx with hu | hv
        · exact Or.inl (Or.inl ⟨hx, hu⟩)
        · exact Or.inr ⟨hx, hv⟩
      · exact Or.inl (Or.inr hx)
    have hcases := (isPreconnected_iff_subset_of_fully_disjoint_closed
      (hP.union hQ)).mp hc _ _ ((hP.inter hU).union hQ) (hP.inter hV) hcover hsep
    rcases hcases with h | h
    · left
      intro x hx
      rcases h (Or.inl hx) with hp | hq
      · exact hp.2
      · exact hIU ⟨hx, hq⟩
    · exact Or.inr (fun x hx => (h (Or.inl hx)).2)
  have hparts := (isPreconnected_iff_subset_of_fully_disjoint_closed
    (hP.inter hQ)).mp hi U V hU hV (fun x hx => hcov hx.1) hdis
  rcases hparts with h | h
  · exact oneSide U V hU hV hcov hdis h
  · exact (oneSide V U hV hU (fun x hx => (hcov hx).symm) hdis.symm h).symm

private theorem image_interior_openEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Topology.IsOpenEmbedding f) (K : Set X) :
    f '' interior K = interior (f '' K) := by
  apply Set.Subset.antisymm (hf.isOpenMap.image_interior_subset K)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := interior_subset hx
  refine ⟨y, ?_, rfl⟩
  have hp := (preimage_interior_subset_interior_preimage hf.continuous) hx
  simpa only [preimage_image_eq _ hf.injective] using hp

private theorem image_regular_openEmbedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Topology.IsOpenEmbedding f) (K : Set X) (hK : IsCompact K)
    (hreg : closure (interior K) = K) :
    closure (interior (f '' K)) = f '' K := by
  apply Set.Subset.antisymm
    (closure_minimal interior_subset (hK.image hf.continuous).isClosed)
  rw [← image_interior_openEmbedding f hf K]
  calc
    f '' K = f '' closure (interior K) := by rw [hreg]
    _ ⊆ closure (f '' interior K) := image_closure_subset_closure_image hf.continuous

private theorem image_frontier_openEmbedding {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Topology.IsOpenEmbedding f) (K : Set X) (hK : IsCompact K) :
    frontier (f '' K) = f '' frontier K := by
  rw [(hK.image hf.continuous).isClosed.frontier_eq, hK.isClosed.frontier_eq,
    ← image_interior_openEmbedding f hf K]
  exact (Set.image_sdiff hf.injective K (interior K)).symm

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

def System.slabWithin (d : System O hO p hp) (j k : ℕ) (i : Index O) : Set O :=
  NestedRegionLayer.layer (d.openTailWithin j i) (d.openTailWithin k i)

def System.slab (d : System O hO p hp) (j k : ℕ) (i : Index O) : Set SphereThree :=
  (Subtype.val : O → SphereThree) '' d.slabWithin j k i

def System.slabCoordinates (d : System O hO p hp) (j k : ℕ) (i : Index O) : Set R3Coordinates :=
  coordinateChart p ⁻¹' d.slab j k i

theorem System.slabWithin_eq (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    d.slabWithin j k i = d.closedTailWithin j i \ interior (d.closedTailWithin k i) := by
  rw [d.interior_closedTailWithin k i]
  rfl

theorem System.strict_tail_nesting (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    d.closedTailWithin k i ⊆ d.openTailWithin j i := by
  intro x hx
  exact d.closedTail_later_subset_tail hjk i ⟨x, hx, rfl⟩

theorem System.slabWithin_closed (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    IsClosed (d.slabWithin j k i) :=
  NestedRegionLayer.layer_closed _ _ (d.openTailWithin_open k i)

theorem System.slabWithin_regular (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    closure (interior (d.slabWithin j k i)) = d.slabWithin j k i :=
  NestedRegionLayer.layer_regular _ _ (d.openTailWithin_open j i)
    (d.openTailWithin_open k i) (d.interior_closedTailWithin j i)
    (d.interior_closedTailWithin k i) (d.strict_tail_nesting hjk i)

theorem System.slabWithin_frontier (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    frontier (d.slabWithin j k i) = d.boundaryWithin j i ∪ d.boundaryWithin k i := by
  change frontier (NestedRegionLayer.layer _ _) = _
  rw [NestedRegionLayer.layer_frontier _ _ (d.openTailWithin_open j i)
    (d.openTailWithin_open k i) (d.interior_closedTailWithin j i)
    (d.strict_tail_nesting hjk i), d.frontier_openTailWithin j i,
    d.frontier_openTailWithin k i]

theorem System.slabWithin_union (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    d.slabWithin j k i ∪ d.closedTailWithin k i = d.closedTailWithin j i := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact hx.1
    · exact subset_closure (d.strict_tail_nesting hjk i hx)
  · intro hx
    by_cases hk : x ∈ d.openTailWithin k i
    · exact Or.inr (subset_closure hk)
    · exact Or.inl ⟨hx, hk⟩

theorem System.slabWithin_inter (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    d.slabWithin j k i ∩ d.closedTailWithin k i = d.boundaryWithin k i := by
  rw [← d.frontier_openTailWithin k i, frontier, (d.openTailWithin_open k i).interior_eq]
  ext x
  constructor
  · rintro ⟨hx, hk⟩
    exact ⟨hk, hx.2⟩
  · rintro ⟨hk, hn⟩
    exact ⟨⟨subset_closure (d.strict_tail_nesting hjk i hk), hn⟩, hk⟩

theorem System.slabWithin_connected (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) : IsConnected (d.slabWithin j k i) := by
  have hc : IsConnected (d.slabWithin j k i ∪ d.closedTailWithin k i) := by
    rw [d.slabWithin_union hjk i]
    exact d.closedTailWithin_connected j i
  have hi : IsConnected (d.slabWithin j k i ∩ d.closedTailWithin k i) := by
    rw [d.slabWithin_inter hjk i]
    exact d.boundaryWithin_connected k i
  exact ⟨hi.nonempty.mono inter_subset_left,
    preconnected_of_closed_union (d.slabWithin_closed j k i) isClosed_closure
      hc.isPreconnected hi.isPreconnected⟩

/-- A concrete compact bound, using the ORIGINAL stage layer and the
SAME later faithful core. No compactness of a closed tail is assumed. -/
theorem System.slabWithin_subset_capture (d : System O hO p hp)
    (j k : ℕ) (i : Index O) :
    d.slabWithin j k i ⊆ (Subtype.val : O → SphereThree) ⁻¹'
      (OriginalCompactLayer.carrier
        (sequence O hO p hp (d.stage j)) (sequence O hO p hp (d.stage k)) i ∪
          d.original k i) := by
  intro x hx
  have hxE : x.val ∈ closedEndBranch (sequence O hO p hp (d.stage j)) i :=
    d.closedTail_subset_branch j i ⟨x, hx.1, rfl⟩
  by_cases ha : x.val ∈ d.original k i
  · exact Or.inr ha
  · left
    change x.val ∈ closure (regionOf (sequence O hO p hp (d.stage j)) i) ∧
      x.val ∉ regionOf (sequence O hO p hp (d.stage k)) i
    refine ⟨((closedEndBranch_eq_original_relative_closure _ i).subset hxE).1, ?_⟩
    intro hk
    apply hx.2
    change x.val ∈ closedEndBranch (sequence O hO p hp (d.stage k)) i ∧
      x.val ∉ d.original k i
    exact ⟨(closedEndBranch_eq_original_relative_closure _ i).symm.subset
      ⟨subset_closure hk, x.property⟩, ha⟩

theorem System.slabWithin_compact (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    IsCompact (d.slabWithin j k i) := by
  let K := OriginalCompactLayer.carrier
    (sequence O hO p hp (d.stage j)) (sequence O hO p hp (d.stage k)) i ∪ d.original k i
  have hK : IsCompact K :=
    (OriginalCompactLayer.isCompact_carrier _ _ i).union (d.original_compact k i)
  have hKO : K ⊆ O := by
    rintro x (hx | hx)
    · exact OriginalCompactLayer.carrier_inside_original _ _ i hx
    · exact d.original_subset_domain k i hx
  exact (OriginalOuterExhaustionGeometry.compact_relative_carrier O K hK hKO).of_isClosed_subset (d.slabWithin_closed j k i) (d.slabWithin_subset_capture j k i)

theorem System.slab_compact (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    IsCompact (d.slab j k i) :=
  (d.slabWithin_compact j k i).image continuous_subtype_val

theorem System.slab_inside (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    d.slab j k i ⊆ O := by
  rintro x ⟨y, hy, rfl⟩
  exact y.property

theorem System.slab_regular (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    closure (interior (d.slab j k i)) = d.slab j k i :=
  image_regular_openEmbedding (Subtype.val : O → SphereThree)
    hO.open_domain.isOpenEmbedding_subtypeVal _ (d.slabWithin_compact j k i)
    (d.slabWithin_regular hjk i)

theorem System.slab_frontier (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    frontier (d.slab j k i) = d.newSurface j i ∪ d.newSurface k i := by
  rw [slab, image_frontier_openEmbedding _ hO.open_domain.isOpenEmbedding_subtypeVal
    _ (d.slabWithin_compact j k i), d.slabWithin_frontier hjk i, Set.image_union,
    d.boundaryWithin_image j i, d.boundaryWithin_image k i]

theorem System.slab_connected (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) : IsConnected (d.slab j k i) :=
  (d.slabWithin_connected hjk i).image _ continuous_subtype_val.continuousOn

theorem System.slab_union_tail (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    d.slab j k i ∪ d.closedTail k i = d.closedTail j i := by
  rw [← d.closedTailWithin_image k i, slab, ← Set.image_union,
    d.slabWithin_union hjk i]
  rfl

theorem System.slab_inter_tail (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    d.slab j k i ∩ d.closedTail k i = d.newSurface k i := by
  rw [← d.closedTailWithin_image k i, slab,
    ← Set.image_inter Subtype.val_injective, d.slabWithin_inter hjk i,
    d.boundaryWithin_image k i]

theorem System.slab_coordinate_image (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    coordinateChart p '' d.slabCoordinates j k i = d.slab j k i := by
  apply Set.image_preimage_eq_of_subset
  intro x hx
  obtain ⟨y, hy⟩ := domain_subset_range O p hp (d.slab_inside j k i hx)
  exact ⟨stableChart y, by simpa only [coordinateChart, Function.comp_apply,
    stableChart.symm_apply_apply] using hy⟩

theorem System.slab_coordinate_compact (d : System O hO p hp) (j k : ℕ) (i : Index O) :
    IsCompact (d.slabCoordinates j k i) := by
  apply (coordinateChart_open p).isEmbedding.isInducing.isCompact_preimage'
    (d.slab_compact j k i)
  rw [← d.slab_coordinate_image j k i]
  exact image_subset_range _ _

theorem System.slab_coordinate_regular (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    closure (interior (d.slabCoordinates j k i)) = d.slabCoordinates j k i := by
  change closure (interior ((coordinateChart p) ⁻¹' d.slab j k i)) = _
  rw [← (coordinateChart_open p).isOpenMap.preimage_interior_eq_interior_preimage
    (coordinateChart_open p).continuous,
    ← (coordinateChart_open p).isOpenMap.preimage_closure_eq_closure_preimage
      (coordinateChart_open p).continuous, d.slab_regular hjk i]
  rfl

theorem System.slab_coordinate_frontier (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    frontier (d.slabCoordinates j k i) =
      boundary (d.core j i) (d.newIndex j i) ∪ boundary (d.core k i) (d.newIndex k i) := by
  change frontier ((coordinateChart p) ⁻¹' d.slab j k i) = _
  rw [← (coordinateChart_open p).isOpenMap.preimage_frontier_eq_frontier_preimage
    (coordinateChart_open p).continuous, d.slab_frontier hjk i]
  change (coordinateChart p) ⁻¹' (coordinateChart p '' _ ∪ coordinateChart p '' _) = _
  rw [preimage_union, preimage_image_eq _ (coordinateChart_open p).injective,
    preimage_image_eq _ (coordinateChart_open p).injective]

theorem System.slab_coordinate_connected (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) : IsConnected (d.slabCoordinates j k i) := by
  have himg : IsConnected (coordinateChart p '' d.slabCoordinates j k i) := by
    rw [d.slab_coordinate_image j k i]
    exact d.slab_connected hjk i
  exact ⟨Set.image_nonempty.mp himg.nonempty,
    (coordinateChart_open p).isEmbedding.isInducing.isPreconnected_image.mp
      himg.isPreconnected⟩

end RauzyN4.OriginalFaithfulEndSystem

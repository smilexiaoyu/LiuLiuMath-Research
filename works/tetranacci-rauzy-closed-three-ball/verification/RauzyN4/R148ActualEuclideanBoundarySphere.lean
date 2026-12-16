import RauzyN4.R148BoundarySphereGluing
import RauzyN4.R148ActualComplementConnected
import DifferentialGeometry.Topology.Manifold.PuncturedConnected
import DifferentialGeometry.Topology.SphereSeparation.Incidence
import Mathlib.Tactic

/-! The constructed relative boundary sphere in the original Euclidean ambient
coordinates.  All three region sets are literal images of the original tile,
its interior, and its complement.  No ambient straightening is asserted.

The final `globalUnivTwoSidedAt` deliberately uses the whole ambient space as
its one neighborhood.  It satisfies the existing weak incidence signature;
it is not a statement about arbitrarily small neighborhoods, local flatness,
one-sided 1-LC, a collar, or tameness. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.SphereSeparation

namespace RauzyN4.R148ActualEuclideanBoundarySphere

open R148ActualSphereCompactification

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev StandardSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- The complete original tile, in the explicit stable-plane coordinates. -/
def euclideanTile : Set Space3 := planeEuclideanHomeomorph '' planeTranslate 0

/-- The complete original interior, with no local window restriction. -/
def euclideanInside : Set Space3 :=
  planeEuclideanHomeomorph '' interior (planeTranslate 0)

/-- The complete original exterior, with no local window restriction. -/
def euclideanOutside : Set Space3 :=
  planeEuclideanHomeomorph '' (planeTranslate 0)ᶜ

def euclideanBoundary : Set Space3 :=
  planeEuclideanHomeomorph '' frontier (planeTranslate 0)

/-- The accepted sphere parameterization followed by the original boundary
inclusion and the explicit Euclidean coordinate homeomorphism. -/
def boundaryEmbedding : C(StandardSphere, Space3) where
  toFun x := planeEuclideanHomeomorph
    (R148BoundarySphereGluing.boundarySphereHomeomorph.symm x).val
  continuous_toFun := planeEuclideanHomeomorph.continuous.comp
    (continuous_subtype_val.comp
      R148BoundarySphereGluing.boundarySphereHomeomorph.symm.continuous)

theorem boundaryEmbedding_isClosedEmbedding : IsClosedEmbedding boundaryEmbedding := by
  have hsub : IsClosedEmbedding (fun x : BoundarySpace => (x : stablePlane)) :=
    isClosed_frontier.isClosedEmbedding_subtypeVal
  exact planeEuclideanHomeomorph.isClosedEmbedding.comp
    (hsub.comp R148BoundarySphereGluing.boundarySphereHomeomorph.symm.isClosedEmbedding)

theorem boundaryEmbedding_injective : Function.Injective boundaryEmbedding :=
  boundaryEmbedding_isClosedEmbedding.injective

theorem boundaryEmbedding_range : Set.range boundaryEmbedding = euclideanBoundary := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(R148BoundarySphereGluing.boundarySphereHomeomorph.symm x).val,
      (R148BoundarySphereGluing.boundarySphereHomeomorph.symm x).property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨R148BoundarySphereGluing.boundarySphereHomeomorph ⟨x, hx⟩, ?_⟩
    change planeEuclideanHomeomorph
      (R148BoundarySphereGluing.boundarySphereHomeomorph.symm
        (R148BoundarySphereGluing.boundarySphereHomeomorph ⟨x, hx⟩)).val = _
    rw [Homeomorph.symm_apply_apply]

/-- Every original boundary point retains its actual ambient coordinates. -/
theorem boundaryEmbedding_boundary_parameter (x : BoundarySpace) :
    boundaryEmbedding (R148BoundarySphereGluing.boundarySphereHomeomorph x) =
      planeEuclideanHomeomorph x.val := by
  change planeEuclideanHomeomorph
    (R148BoundarySphereGluing.boundarySphereHomeomorph.symm
      (R148BoundarySphereGluing.boundarySphereHomeomorph x)).val = _
  rw [Homeomorph.symm_apply_apply]

theorem euclideanTile_preimage :
    planeEuclideanHomeomorph ⁻¹' euclideanTile = planeTranslate 0 :=
  planeEuclideanHomeomorph.preimage_image _

theorem euclideanInside_preimage :
    planeEuclideanHomeomorph ⁻¹' euclideanInside = interior (planeTranslate 0) :=
  planeEuclideanHomeomorph.preimage_image _

theorem euclideanOutside_preimage :
    planeEuclideanHomeomorph ⁻¹' euclideanOutside = (planeTranslate 0)ᶜ :=
  planeEuclideanHomeomorph.preimage_image _

theorem euclideanBoundary_preimage :
    planeEuclideanHomeomorph ⁻¹' euclideanBoundary = frontier (planeTranslate 0) :=
  planeEuclideanHomeomorph.preimage_image _

theorem euclideanTile_isCompact : IsCompact euclideanTile :=
  R148ActualSphereSides.originalPlaneTile_isCompact.image planeEuclideanHomeomorph.continuous

theorem euclideanTile_isClosed : IsClosed euclideanTile := euclideanTile_isCompact.isClosed

theorem euclideanInside_eq_interior : euclideanInside = interior euclideanTile :=
  planeEuclideanHomeomorph.image_interior _

theorem euclideanOutside_eq_compl : euclideanOutside = euclideanTileᶜ :=
  planeEuclideanHomeomorph.image_compl _

theorem euclideanBoundary_eq_frontier : euclideanBoundary = frontier euclideanTile :=
  planeEuclideanHomeomorph.image_frontier _

theorem boundaryEmbedding_range_eq_frontier :
    Set.range boundaryEmbedding = frontier euclideanTile :=
  boundaryEmbedding_range.trans euclideanBoundary_eq_frontier

theorem euclideanBoundary_isClosed : IsClosed euclideanBoundary := by
  rw [euclideanBoundary_eq_frontier]
  exact isClosed_frontier

theorem euclideanBoundary_isCompact : IsCompact euclideanBoundary := by
  rw [euclideanBoundary_eq_frontier]
  exact euclideanTile_isCompact.of_isClosed_subset isClosed_frontier
    euclideanTile_isClosed.frontier_subset

theorem euclideanInside_isOpen : IsOpen euclideanInside := by
  rw [euclideanInside_eq_interior]
  exact isOpen_interior

theorem euclideanOutside_isOpen : IsOpen euclideanOutside := by
  rw [euclideanOutside_eq_compl]
  exact euclideanTile_isClosed.isOpen_compl

theorem closureInside : closure euclideanInside = euclideanTile := by
  change closure (planeEuclideanHomeomorph '' interior (planeTranslate 0)) =
    planeEuclideanHomeomorph '' planeTranslate 0
  rw [← planeEuclideanHomeomorph.image_closure, original_regular_closed]

theorem closureOutside : closure euclideanOutside = euclideanInsideᶜ := by
  rw [euclideanOutside_eq_compl, closure_compl, ← euclideanInside_eq_interior]

theorem euclideanTile_regularClosed :
    closure (interior euclideanTile) = euclideanTile := by
  rw [← euclideanInside_eq_interior]
  exact closureInside

theorem euclideanInside_disjoint_outside : Disjoint euclideanInside euclideanOutside := by
  rw [disjoint_left]
  intro x hx hi
  rw [euclideanInside_eq_interior] at hx
  rw [euclideanOutside_eq_compl] at hi
  exact hi (interior_subset hx)

theorem euclideanInside_union_outside :
    euclideanInside ∪ euclideanOutside = euclideanBoundaryᶜ := by
  rw [euclideanInside_eq_interior, euclideanOutside_eq_compl,
    euclideanBoundary_eq_frontier, compl_frontier_eq_union_interior,
    euclideanTile_isClosed.isOpen_compl.interior_eq]

theorem euclideanInside_union_boundary :
    euclideanInside ∪ euclideanBoundary = euclideanTile := by
  rw [euclideanInside_eq_interior, euclideanBoundary_eq_frontier,
    ← closure_eq_interior_union_frontier, euclideanTile_isClosed.closure_eq]

theorem euclideanOutside_union_boundary :
    euclideanOutside ∪ euclideanBoundary = euclideanInsideᶜ := by
  rw [← closureOutside, closure_eq_self_union_frontier, euclideanOutside_eq_compl,
    frontier_compl, ← euclideanBoundary_eq_frontier]

theorem closures_inter_eq_boundary :
    closure euclideanInside ∩ closure euclideanOutside = euclideanBoundary := by
  rw [closureInside, euclideanBoundary_eq_frontier,
    frontier_eq_closure_inter_closure, euclideanTile_isClosed.closure_eq,
    ← euclideanOutside_eq_compl]

theorem closures_union_eq_univ :
    closure euclideanInside ∪ closure euclideanOutside = Set.univ := by
  rw [closureInside, closureOutside]
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_cases hx : x ∈ euclideanTile
  · exact Or.inl hx
  · exact Or.inr (fun hi => hx (by
      rw [euclideanInside_eq_interior] at hi
      exact interior_subset hi))

theorem frontierInside : frontier euclideanInside = euclideanBoundary := by
  rw [euclideanInside_isOpen.frontier_eq, closureInside,
    euclideanBoundary_eq_frontier, frontier, euclideanTile_isClosed.closure_eq,
    ← euclideanInside_eq_interior]

theorem frontierOutside : frontier euclideanOutside = euclideanBoundary := by
  rw [euclideanOutside_eq_compl, frontier_compl, ← euclideanBoundary_eq_frontier]

theorem boundary_subset_closureInside : euclideanBoundary ⊆ closure euclideanInside := by
  rw [closureInside, euclideanBoundary_eq_frontier]
  exact euclideanTile_isClosed.frontier_subset

theorem boundary_subset_closureOutside : euclideanBoundary ⊆ closure euclideanOutside := by
  rw [← closures_inter_eq_boundary]
  exact inter_subset_right

theorem euclideanInside_isPathConnected : IsPathConnected euclideanInside :=
  original_interior_isPathConnected.image planeEuclideanHomeomorph.continuous

/-- Removing the compactification point from the accepted connected exterior
does not disconnect it: the open exterior is a genuine three-manifold. -/
theorem originalPlaneOutside_isPathConnected : IsPathConnected ((planeTranslate 0)ᶜ) := by
  let U : TopologicalSpace.Opens SphereThree :=
    ⟨R148ActualSphereSides.outside, R148ActualSphereSides.outside_isOpen⟩
  letI : ConnectedSpace U :=
    Subtype.connectedSpace R148ActualComplementConnected.actualOutside_isConnected
  let p : U := ⟨infinity, R148ActualSphereSides.infinity_mem_outside⟩
  have hdim : 1 < Module.rank ℝ Space3 := by
    rw [← Module.finrank_eq_rank']
    norm_num [Space3, Module.finrank_fin_fun]
  have hpunctured : IsPathConnected ({p}ᶜ : Set U) :=
    ChartedSpace.isPathConnected_compl_singleton (E := Space3) hdim p
  have himage : (Subtype.val : U → SphereThree) '' ({p}ᶜ : Set U) =
      R148ActualSphereSides.outside \ {infinity} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.property, ?_⟩
      intro he
      apply hz
      apply Subtype.ext
      exact Set.mem_singleton_iff.mp he
    · rintro ⟨hy, hne⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      intro he
      apply hne
      exact congrArg (fun z : U => (z : SphereThree)) (Set.mem_singleton_iff.mp he)
  have hfinite : IsPathConnected (R148ActualSphereSides.outside \ {infinity}) := by
    rw [← himage]
    exact hpunctured.image continuous_subtype_val
  have hplaneImage : planeToSphere '' (planeTranslate 0)ᶜ =
      R148ActualSphereSides.outside \ {infinity} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, planeToSphere_ne_infinity x⟩
      change x ∈ planeToSphere ⁻¹' R148ActualSphereSides.outside
      rw [R148ActualSphereSides.outside_preimage]
      exact hx
    · rintro ⟨hy, hne⟩
      have hrange : y ∈ Set.range planeToSphere := by
        rw [planeToSphere_range]
        exact hne
      obtain ⟨x, rfl⟩ := hrange
      refine ⟨x, ?_, rfl⟩
      rw [← R148ActualSphereSides.outside_preimage]
      exact hy
  apply planeToSphere_isOpenEmbedding.isEmbedding.isInducing.isPathConnected_iff.mpr
  rw [hplaneImage]
  exact hfinite

theorem euclideanOutside_isPathConnected : IsPathConnected euclideanOutside :=
  originalPlaneOutside_isPathConnected.image planeEuclideanHomeomorph.continuous

theorem euclideanInside_isConnected : IsConnected euclideanInside :=
  euclideanInside_isPathConnected.isConnected

theorem euclideanOutside_isConnected : IsConnected euclideanOutside :=
  euclideanOutside_isPathConnected.isConnected

theorem euclideanInside_ne_outside : euclideanInside ≠ euclideanOutside := by
  intro he
  obtain ⟨x, hx⟩ := euclideanInside_isConnected.nonempty
  exact Set.disjoint_left.mp euclideanInside_disjoint_outside hx (he ▸ hx)

/-- The literal full complement pair, constructed without caller side data. -/
def actualComplementPair : ComplementPair euclideanBoundary where
  left := euclideanInside
  right := euclideanOutside
  isOpen_left := euclideanInside_isOpen
  isOpen_right := euclideanOutside_isOpen
  isConnected_left := euclideanInside_isConnected
  isConnected_right := euclideanOutside_isConnected
  disjoint := euclideanInside_disjoint_outside
  union_eq_compl := euclideanInside_union_outside

theorem connectedComponentIn_eq_inside {x : Space3} (hx : x ∈ euclideanInside) :
    connectedComponentIn euclideanBoundaryᶜ x = euclideanInside := by
  apply Subset.antisymm
  · rcases actualComplementPair.subset_left_or_subset_right
      isPreconnected_connectedComponentIn
      (connectedComponentIn_subset euclideanBoundaryᶜ x) with h | h
    · exact h
    · exact (Set.disjoint_left.mp euclideanInside_disjoint_outside hx
        (h (mem_connectedComponentIn (actualComplementPair.left_subset_compl hx)))).elim
  · exact euclideanInside_isConnected.isPreconnected.subset_connectedComponentIn hx
      actualComplementPair.left_subset_compl

theorem connectedComponentIn_eq_outside {x : Space3} (hx : x ∈ euclideanOutside) :
    connectedComponentIn euclideanBoundaryᶜ x = euclideanOutside := by
  apply Subset.antisymm
  · rcases actualComplementPair.subset_left_or_subset_right
      isPreconnected_connectedComponentIn
      (connectedComponentIn_subset euclideanBoundaryᶜ x) with h | h
    · exact (Set.disjoint_left.mp euclideanInside_disjoint_outside
        (h (mem_connectedComponentIn (actualComplementPair.right_subset_compl hx))) hx).elim
    · exact h
  · exact euclideanOutside_isConnected.isPreconnected.subset_connectedComponentIn hx
      actualComplementPair.right_subset_compl

theorem every_complement_component {x : Space3} (hx : x ∈ euclideanBoundaryᶜ) :
    connectedComponentIn euclideanBoundaryᶜ x = euclideanInside ∨
      connectedComponentIn euclideanBoundaryᶜ x = euclideanOutside := by
  rw [← euclideanInside_union_outside] at hx
  rcases hx with hi | ho
  · exact Or.inl (connectedComponentIn_eq_inside hi)
  · exact Or.inr (connectedComponentIn_eq_outside ho)

theorem closureOutside_not_isCompact : ¬ IsCompact (closure euclideanOutside) := by
  intro hc
  have hu : IsCompact (Set.univ : Set Space3) := by
    rw [← closures_union_eq_univ]
    rw [closureInside]
    exact euclideanTile_isCompact.union hc
  exact noncompact_univ Space3 hu

/-- A genuine global side certificate, with the compact side literally the
original tile interior.  This is not an ambient Schoenflies theorem. -/
def actualSphereSides : SphereSides euclideanBoundary :=
  actualComplementPair.toSphereSides
    (by
      change IsCompact (closure euclideanInside)
      rw [closureInside]
      exact euclideanTile_isCompact)
    closureOutside_not_isCompact
    boundary_subset_closureInside boundary_subset_closureOutside

theorem actualSphereSides_compactSide :
    actualSphereSides.compactSide = euclideanInside := rfl

theorem actualSphereSides_endSide :
    actualSphereSides.endSide = euclideanOutside := rfl

/-- The weak library signature permits this global-univ neighborhood.
This definition asserts no arbitrary-small-neighborhood or 1-LC property. -/
def globalUnivTwoSidedAt (x : Space3) : LocalTwoSidedAt euclideanBoundary x where
  neighborhood := Set.univ
  negative := euclideanInside
  positive := euclideanOutside
  isOpen_neighborhood := isOpen_univ
  mem_neighborhood := Set.mem_univ x
  isConnected_negative := euclideanInside_isConnected
  isConnected_positive := euclideanOutside_isConnected
  disjoint := euclideanInside_disjoint_outside
  punctured_eq := by
    rw [← Set.compl_eq_univ_sdiff]
    exact euclideanInside_union_outside.symm
  central_subset_closure_negative := by
    simpa only [Set.univ_inter] using boundary_subset_closureInside
  central_subset_closure_positive := by
    simpa only [Set.univ_inter] using boundary_subset_closureOutside

/-- Only the weak `LocallyTwoSided` signature, witnessed globally by `univ`. -/
theorem weakLocallyTwoSided_via_globalUniv : LocallyTwoSided euclideanBoundary :=
  fun x _ => ⟨globalUnivTwoSidedAt x⟩

end RauzyN4.R148ActualEuclideanBoundarySphere

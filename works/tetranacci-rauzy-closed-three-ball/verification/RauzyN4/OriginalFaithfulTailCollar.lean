import RauzyN4.OriginalFaithfulCompactCore
import RauzyN4.RootSurfaceCollar

/-!
Actual relative geometry for the SAME faithful core.  Its protected old
root lies in the interior of the core RELATIVE to the fixed closed end.
Every other boundary component lies in the ambient interior of that end
and admits a genuine two-sided collar entirely inside it.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulTailCollar

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces OriginalCompactLayer
open OriginalLayerPolyhedron OriginalRelativeLayerSource OriginalClosedSideGeometry
open OriginalRegionLayerGeometry OriginalRootNormalMinimalCore RootNormalCoreState

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}

/-- The original compact layer equals its original closed end near the
old root, not only another compact layer. -/
theorem coordinate_layer_end_germ (C D : EndSurfaceCore O hO p)
    (hCD : C.carrier ⊆ interior D.carrier) (i : Index O) :
    ∃ V : Set R3Coordinates, IsOpen V ∧ rootCoordinates C i ⊆ V ∧
      coordinateCarrier C D i ∩ V = endCoordinates C i ∩ V := by
  refine ⟨coordinateChart p ⁻¹' interior D.carrier,
    isOpen_interior.preimage (coordinateChart_open p).continuous, ?_, ?_⟩
  · intro x hx
    exact hCD (surface_subset_core C i ⟨x, hx, rfl⟩)
  · ext x
    constructor
    · rintro ⟨hx, hxD⟩
      exact ⟨carrier_in_earlier_branch C D i hx, hxD⟩
    · rintro ⟨hx, hxD⟩
      refine ⟨?_, hxD⟩
      change coordinateChart p x ∈ carrier C D i
      refine ⟨((closedEndBranch_eq_original_relative_closure C i).subset hx).1, ?_⟩
      intro hD
      exact connectedComponentIn_subset _ _ hD (interior_subset hxD)

variable {hp : p ∉ O} {n : ℕ} {i : Index O}
  {b : surface (sequence O hO p hp n) i}

def leftSide (d : Result O hO p hp n i b) :
    Set (endCoordinates (sequence O hO p hp n) i) :=
  (Subtype.val : endCoordinates (sequence O hO p hp n) i → R3Coordinates) ⁻¹'
    d.state.core.carrier

theorem core_end_germ (d : Result O hO p hp n i b) :
    ∃ V : Set R3Coordinates, IsOpen V ∧ rootCoordinates (sequence O hO p hp n) i ⊆ V ∧
      d.state.core.carrier ∩ V = endCoordinates (sequence O hO p hp n) i ∩ V :=
  compose_germs d.state.germ
    (coordinate_layer_end_germ (sequence O hO p hp n)
      (sequence O hO p hp d.referenceStage)
      (OriginalLayerExhaustion.strict_nested O hO p hp d.reference_late) i)

/-- The old root is not a boundary component of `leftSide` inside the
closed end.  This is the precise relative-topology consequence of the germ. -/
theorem root_preimage_interior (d : Result O hO p hp n i b) :
    (Subtype.val : endCoordinates (sequence O hO p hp n) i → R3Coordinates) ⁻¹'
      rootCoordinates (sequence O hO p hp n) i ⊆ interior (leftSide d) := by
  obtain ⟨V, hV, hSV, hg⟩ := core_end_germ d
  let W : Set (endCoordinates (sequence O hO p hp n) i) := Subtype.val ⁻¹' V
  have hW : IsOpen W := hV.preimage continuous_subtype_val
  have hWP : W ⊆ leftSide d := by
    intro x hx
    exact (hg.symm.subset ⟨x.property, hx⟩).1
  intro x hx
  exact interior_maximal hWP hW (hSV hx)

abbrev boundary (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space) :
    Set R3Coordinates :=
  (connectedComponentComplex (boundaryComplex 3 d.state.core.complex) t).space

def boundaryInside (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space) :
    boundary d t ⊆ endCoordinates (sequence O hO p hp n) i :=
  ((ActualCoreComponents.component_subset (boundaryComplex 3 d.state.core.complex) t).trans
    (boundaryComplex_space_subset 3 d.state.core.complex)).trans d.state.core.inside

theorem boundary_inside_interior (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    boundary d t ⊆ interior (endCoordinates (sequence O hO p hp n) i) := by
  have hopen := (original_closed_side (sequence O hO p hp n) hp i).inner_open
  intro x hx
  exact interior_maximal inter_subset_left hopen
    ⟨boundaryInside d t hx, disjoint_left.mp hdis hx⟩

/-- The whole collar is constructed in the open root-free part of the
same original end, then corestricted to that end. -/
theorem exists_boundary_collar (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    Nonempty (ThreeManifold.TwoSidedCollar (ContinuousMap.inclusion (boundaryInside d t))) := by
  let C := sequence O hO p hp n
  let L := connectedComponentComplex (boundaryComplex 3 d.state.core.complex) t
  letI : Finite (boundaryComplex 3 d.state.core.complex).faces :=
    (boundaryComplex_faces_finite 3 d.state.core.complex).to_subtype
  letI : Finite L.faces :=
    (connectedComponentComplex_faces_finite (boundaryComplex 3 d.state.core.complex) t).to_subtype
  have hL : IsCombinatorialManifold 2 L :=
    (isCombinatorialManifold_boundaryComplex d.state.core.complex
      d.state.core.manifold).connectedComponentComplex t
  let V := endCoordinates C i ∩ (rootCoordinates C i)ᶜ
  have hV : IsOpen V := (original_closed_side C hp i).inner_open
  have hLV : L.space ⊆ V := fun x hx =>
    ⟨boundaryInside d t hx, disjoint_left.mp hdis hx⟩
  obtain ⟨c⟩ := RootSurfaceCollar.exists_collar L hL (by simp [R3Coordinates]) V hV hLV
  let cE : ThreeManifold.TwoSidedCollar (Subtype.val : L.space → R3Coordinates) := {
    toFun := Subtype.val ∘ c.toFun
    isOpenEmbedding_toFun := hV.isOpenEmbedding_subtypeVal.comp c.isOpenEmbedding_toFun
    zero_eq := fun s => congrArg Subtype.val (c.zero_eq s)
  }
  have hrange : cE.range ⊆ endCoordinates C i := by
    rintro x ⟨q, rfl⟩
    exact (c.toFun q).property.1
  exact ⟨cE.codRestrict (endCoordinates C i) hrange⟩

/-- The unique new boundary from the same core supplies all collar
hypotheses; no replacement surface or end is introduced. -/
theorem exists_new_boundary_collar (d : Result O hO p hp n i b) :
    ∃ t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space,
      frontier d.state.core.carrier = rootCoordinates (sequence O hO p hp n) i ∪ boundary d t ∧
      Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i) ∧
      Nonempty (ThreeManifold.TwoSidedCollar (ContinuousMap.inclusion (boundaryInside d t))) := by
  obtain ⟨r, t, hrt, hr, _hall, hfront, _htailfront⟩ := d.two_actual_boundary_components
  have hd : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i) := by
    rw [← hr]
    exact pairwise_disjoint_connectedComponentComplex_space
      (boundaryComplex 3 d.state.core.complex) (Ne.symm hrt)
  exact ⟨t, hfront, hd, exists_boundary_collar d t hd⟩

end RauzyN4.OriginalFaithfulTailCollar

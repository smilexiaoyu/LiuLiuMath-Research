import RauzyN4.OriginalFaithfulTailRegularity

/-!
The actual later new boundary has a collar inside every earlier actual
closed tail.  The whole collar is built in the root-free open part of
the later original end, then transported by the original chart and
corestricted.  The inclusion of a closed end is never treated as open.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalClosedSideGeometry
open OriginalLayerPolyhedron OriginalRelativeLayerSource OriginalFaithfulTailCollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance crossStageCollarLocallyPathConnected : LocallyPathConnectedSpace SphereThree :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
local instance crossStageCollarDecidableEq : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

/-- Retain the ambient collar and its actual range bound from the same
root-free finite PL collar construction used for the tail cover. -/
theorem System.exists_ambient_new_boundary_collar (d : System O hO p hp)
    (k : ℕ) (i : Index O) :
    ∃ c : ThreeManifold.TwoSidedCollar
      (Subtype.val : boundary (d.core k i) (d.newIndex k i) → R3Coordinates),
      c.range ⊆ endCoordinates (sequence O hO p hp (d.stage k)) i := by
  let C := sequence O hO p hp (d.stage k)
  let A := (d.core k i).state.core
  let t := d.newIndex k i
  let L := connectedComponentComplex (boundaryComplex 3 A.complex) t
  letI : Finite (boundaryComplex 3 A.complex).faces :=
    (boundaryComplex_faces_finite 3 A.complex).to_subtype
  letI : Finite L.faces :=
    (connectedComponentComplex_faces_finite (boundaryComplex 3 A.complex) t).to_subtype
  have hL : IsCombinatorialManifold 2 L :=
    (isCombinatorialManifold_boundaryComplex A.complex A.manifold).connectedComponentComplex t
  let V := endCoordinates C i ∩ (rootCoordinates C i)ᶜ
  have hV : IsOpen V := (original_closed_side C hp i).inner_open
  have hLV : L.space ⊆ V := fun x hx =>
    ⟨boundaryInside (d.core k i) t hx, disjoint_left.mp (d.new_disjoint_root k i) hx⟩
  obtain ⟨c⟩ := RootSurfaceCollar.exists_collar L hL (by simp [R3Coordinates]) V hV hLV
  let cE : ThreeManifold.TwoSidedCollar (Subtype.val : L.space → R3Coordinates) := {
    toFun := Subtype.val ∘ c.toFun
    isOpenEmbedding_toFun := hV.isOpenEmbedding_subtypeVal.comp c.isOpenEmbedding_toFun
    zero_eq := fun s => congrArg Subtype.val (c.zero_eq s)
  }
  refine ⟨cE, ?_⟩
  rintro x ⟨q, rfl⟩
  exact (c.toFun q).property.1

theorem System.new_boundary_point_in_branch (d : System O hO p hp)
    (k : ℕ) (i : Index O)
    (x : boundary (d.core k i) (d.newIndex k i)) :
    coordinateChart p x.val ∈ closedEndBranch (sequence O hO p hp (d.stage k)) i :=
  (end_image (sequence O hO p hp (d.stage k)) hp i).subset
    ⟨x.val, boundaryInside (d.core k i) (d.newIndex k i) x.property, rfl⟩

/-- The literal restricted chart map from the later coordinate boundary
into the earlier closed tail, both based on the supplied actual system. -/
def System.coordinateBoundaryToEarlierTailWithin (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    C(boundary (d.core k i) (d.newIndex k i), d.closedTailWithin j i) :=
  ⟨fun x => ⟨⟨coordinateChart p x.val,
      (branchSubsetExterior _ i (d.new_boundary_point_in_branch k i x)).1⟩,
      subset_closure (d.later_branch_subset_tail hjk i
        (d.new_boundary_point_in_branch k i x))⟩,
    (((coordinateChart_open p).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩

theorem System.exists_later_boundary_collar (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    Nonempty (ThreeManifold.TwoSidedCollar
      (d.coordinateBoundaryToEarlierTailWithin hjk i)) := by
  obtain ⟨cE, hcE⟩ := d.exists_ambient_new_boundary_collar k i
  let cS : ThreeManifold.TwoSidedCollar
      (fun x : boundary (d.core k i) (d.newIndex k i) => coordinateChart p x.val) := {
    toFun := coordinateChart p ∘ cE.toFun
    isOpenEmbedding_toFun := (coordinateChart_open p).comp cE.isOpenEmbedding_toFun
    zero_eq := fun s => congrArg (coordinateChart p) (cE.zero_eq s)
  }
  have hcSE : cS.range ⊆ closedEndBranch (sequence O hO p hp (d.stage k)) i := by
    rintro x ⟨q, rfl⟩
    exact (end_image (sequence O hO p hp (d.stage k)) hp i).subset
      ⟨cE.toFun q, hcE ⟨q, rfl⟩, rfl⟩
  have hcSO : cS.range ⊆ O :=
    fun _ hx => (branchSubsetExterior _ i (hcSE hx)).1
  let cO := cS.codRestrict O hcSO
  have hcOT : cO.range ⊆ d.closedTailWithin j i := by
    rintro x ⟨q, rfl⟩
    exact subset_closure (d.later_branch_subset_tail hjk i (hcSE ⟨q, rfl⟩))
  exact ⟨cO.codRestrict (d.closedTailWithin j i) hcOT⟩

end RauzyN4.OriginalFaithfulEndSystem

import RauzyN4.OriginalFaithfulTailSides
import RauzyN4.RelativeRegularClosedCover
import RauzyN4.CollaredClosureComplement

/-!
The same faithful core and its genuine new boundary give the actual
collared closed decomposition of the original end.  The two boundary
maps are injective, the core captures the end, and the accepted closed
cover theorem therefore makes the new boundary generate its SAME closed
tail.  This yields a literal boundary-to-tail fundamental-group isomorphism.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.OriginalFaithfulTailCollar

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalLayerPolyhedron OriginalRelativeLayerSource OriginalClosedSideGeometry
open OriginalRootNormalMinimalCore MixedCoreGoal TerminalCollarPrimitives

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {n : ℕ} {i : Index O}
  {b : surface (sequence O hO p hp n) i}

theorem core_regularClosed (d : Result O hO p hp n i b) :
    closure (interior d.state.core.carrier) = d.state.core.carrier :=
  (isPolyhedron_space d.state.core.complex).isClosed.closure_interior_subset.antisymm
    (d.state.core.manifold.subset_closure_interior_space (by simp [R3Coordinates]))

theorem left_regularClosed (d : Result O hO p hp n i b) :
    closure (interior (leftSide d)) = leftSide d :=
  RelativeRegularClosedCover.subtype_regularClosed d.state.core.inside (core_regularClosed d)

theorem left_frontier (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hfront : frontier d.state.core.carrier =
      rootCoordinates (sequence O hO p hp n) i ∪ boundary d t)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    frontier (leftSide d) = Set.range (ContinuousMap.inclusion (boundaryInside d t)) := by
  have hf := RelativeRegularClosedCover.subtype_frontier_eq
    (isPolyhedron_space d.state.core.complex).isClosed hfront
    (root_preimage_interior d) (boundary_inside_interior d t hdis)
  exact hf.trans (RelativeRegularClosedCover.range_subtype_inclusion (boundaryInside d t)).symm

theorem actual_closed_cover (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hfront : frontier d.state.core.carrier =
      rootCoordinates (sequence O hO p hp n) i ∪ boundary d t)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    leftSide d ∪ rightSide d = univ ∧
      leftSide d ∩ rightSide d = Set.range (ContinuousMap.inclusion (boundaryInside d t)) ∧
      closure (leftSide d \ rightSide d) = leftSide d ∧
      closure (rightSide d \ leftSide d) = rightSide d :=
  RelativeRegularClosedCover.subtype_closed_cover d.state.core.inside (core_regularClosed d)
    hfront (root_preimage_interior d) (boundary_inside_interior d t hdis)

theorem boundary_pathConnected (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space) :
    IsPathConnected (boundary d t) := by
  letI : Finite (boundaryComplex 3 d.state.core.complex).faces :=
    (boundaryComplex_faces_finite 3 d.state.core.complex).to_subtype
  let L := connectedComponentComplex (boundaryComplex 3 d.state.core.complex) t
  letI : Finite L.faces :=
    (connectedComponentComplex_faces_finite (boundaryComplex 3 d.state.core.complex) t).to_subtype
  exact SimplicialComplex.isPathConnected_geometricSpace L
    (isConnected_connectedComponentComplex_space (boundaryComplex 3 d.state.core.complex) t)

theorem right_pathConnected (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hfront : frontier d.state.core.carrier =
      rootCoordinates (sequence O hO p hp n) i ∪ boundary d t)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    IsPathConnected (rightSide d) := by
  letI : PathConnectedSpace (boundary d t) :=
    isPathConnected_iff_pathConnectedSpace.mp (boundary_pathConnected d t)
  obtain ⟨c⟩ := exists_boundary_collar d t hdis
  exact CollaredClosureComplement.isPathConnected_closure_compl c
    (left_regularClosed d) (left_frontier d t hfront hdis) (outside_pathConnected d)

/-- Every hypothesis of the accepted collared-cover consumer is paid by
the same actual core.  Both maps are the original literal side inclusions. -/
theorem new_boundary_bijective (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hfront : frontier d.state.core.carrier =
      rootCoordinates (sequence O hO p hp n) i ∪ boundary d t)
    (hdis : Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i)) :
    ∃ hBQ : Set.range (ContinuousMap.inclusion (boundaryInside d t)) ⊆ rightSide d,
      ∀ x : boundary d t,
        Function.Bijective (FundamentalGroup.map (rightBoundary d t hBQ) x) := by
  letI : PathConnectedSpace (boundary d t) :=
    isPathConnected_iff_pathConnectedSpace.mp (boundary_pathConnected d t)
  obtain ⟨c⟩ := exists_boundary_collar d t hdis
  obtain ⟨hcover, hmeet, hPcl, hQcl⟩ := actual_closed_cover d t hfront hdis
  let hBQ := hmeet.symm.subset.trans inter_subset_right
  have hL : ∀ x : boundary d t, Function.Injective (FundamentalGroup.map
      (domainBoundaryInclusion c (hmeet.symm.subset.trans inter_subset_left)) x) := by
    intro x
    exact left_boundary_injective d t x
  have hR : ∀ x : boundary d t, Function.Injective (FundamentalGroup.map
      (domainBoundaryInclusion c hBQ) x) := by
    intro x
    exact right_boundary_injective d t hBQ x
  have hsurj := CapturedClosedCover.right_boundary_surjective_of_left_captures c
    hcover hmeet hPcl hQcl hL hR (left_pathConnected d)
    (right_pathConnected d t hfront hdis) (left_captures d)
  exact ⟨hBQ, fun x => ⟨right_boundary_injective d t hBQ x, hsurj x⟩⟩

/-- The original produced result supplies its own new boundary; no
surface, collar, cover or boundary-group surjectivity is a caller input. -/
theorem exists_new_boundary_bijective (d : Result O hO p hp n i b) :
    ∃ t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space,
      ∃ hBQ : Set.range (ContinuousMap.inclusion (boundaryInside d t)) ⊆ rightSide d,
        frontier d.state.core.carrier =
          rootCoordinates (sequence O hO p hp n) i ∪ boundary d t ∧
        Disjoint (boundary d t) (rootCoordinates (sequence O hO p hp n) i) ∧
        ∀ x : boundary d t,
          Function.Bijective (FundamentalGroup.map (rightBoundary d t hBQ) x) := by
  obtain ⟨t, hfront, hdis, _⟩ := exists_new_boundary_collar d
  obtain ⟨hBQ, hbij⟩ := new_boundary_bijective d t hfront hdis
  exact ⟨t, hBQ, hfront, hdis, hbij⟩

end RauzyN4.OriginalFaithfulTailCollar

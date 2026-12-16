import RauzyN4.OriginalFaithfulTailEquivalence
import RauzyN4.ActualSurfaceFinitePresentation

/-!
Genuine finite presentation of the same new closed tail.  It is obtained
from the proved literal boundary-to-tail isomorphism and the already
classified actual finite PL surface.  No finite-presentation hypothesis
on an end group or on an image subgroup is assumed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulTailCollar

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalRelativeLayerSource OriginalClosedSideGeometry OriginalRootNormalMinimalCore

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {n : ℕ} {i : Index O}
  {b : surface (sequence O hO p hp n) i}

/-- Every actual connected boundary component has the paid finite surface
presentation, at each of its actual points. -/
theorem boundary_finitelyPresented (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (x : boundary d t) :
    Group.IsFinitelyPresented (FundamentalGroup (boundary d t) x) := by
  letI : Finite (boundaryComplex 3 d.state.core.complex).faces :=
    (boundaryComplex_faces_finite 3 d.state.core.complex).to_subtype
  let L := connectedComponentComplex (boundaryComplex 3 d.state.core.complex) t
  letI : Finite L.faces :=
    (connectedComponentComplex_faces_finite (boundaryComplex 3 d.state.core.complex) t).to_subtype
  have hL : IsCombinatorialManifold 2 L :=
    (isCombinatorialManifold_boundaryComplex d.state.core.complex
      d.state.core.manifold).connectedComponentComplex t
  exact ActualSurfaceFinitePresentation.finite_pl_surface_fp L hL
    (isConnected_connectedComponentComplex_space (boundaryComplex 3 d.state.core.complex) t) x

/-- The actual closed coordinate tail has a finitely presented fundamental
group at every point, not merely at points on its frontier. -/
theorem right_finitelyPresented (d : Result O hO p hp n i b) (y : rightSide d) :
    Group.IsFinitelyPresented (FundamentalGroup (rightSide d) y) := by
  obtain ⟨t, hfront, hdis, _⟩ := exists_new_boundary_collar d
  obtain ⟨hBQ, hbij⟩ := new_boundary_bijective d t hfront hdis
  letI : PathConnectedSpace (boundary d t) :=
    isPathConnected_iff_pathConnectedSpace.mp (boundary_pathConnected d t)
  letI : PathConnectedSpace (rightSide d) :=
    isPathConnected_iff_pathConnectedSpace.mp (right_pathConnected d t hfront hdis)
  let x : boundary d t := Classical.arbitrary _
  letI : Group.IsFinitelyPresented (FundamentalGroup (boundary d t) x) :=
    boundary_finitelyPresented d t x
  let f := FundamentalGroup.map (rightBoundary d t hBQ) x
  letI : Group.IsFinitelyPresented
      (FundamentalGroup (rightSide d) (rightBoundary d t hBQ x)) :=
    Group.IsFinitelyPresented.equiv (MulEquiv.ofBijective f (hbij x))
  exact Group.IsFinitelyPresented.equiv
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (rightBoundary d t hBQ x) y)

/-- The target is the original-domain closure of the SAME original open
tail, with its original subspace topology and arbitrary original basepoint. -/
theorem original_tail_finitelyPresented (d : Result O hO p hp n i b)
    (y : originalTailClosure d) :
    Group.IsFinitelyPresented (FundamentalGroup (originalTailClosure d) y) := by
  obtain ⟨t, hfront, hdis, _⟩ := exists_new_boundary_collar d
  let f := coordinateChart p ∘
    (Subtype.val : endCoordinates (sequence O hO p hp n) i → R3Coordinates)
  have hf : Topology.IsEmbedding f :=
    (coordinateChart_open p).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  let e : rightSide d ≃ₜ originalTailClosure d :=
    (hf.homeomorphImage (rightSide d)).trans
      (Homeomorph.setCongr (original_right_image d t hfront hdis))
  letI : Group.IsFinitelyPresented (FundamentalGroup (rightSide d) (e.symm y)) :=
    right_finitelyPresented d (e.symm y)
  exact Group.IsFinitelyPresented.equiv
    (fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv
      (e.symm y) y (e.apply_symm_apply y))

end RauzyN4.OriginalFaithfulTailCollar

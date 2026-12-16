import RauzyN4.OriginalFaithfulTailCollar
import RauzyN4.CapturedClosedCover

/-! Literal side maps for the SAME faithful core inside its fixed
original end.  Path-connectedness of the open tail is paid by the actual
saturation.  The left group captures the end and each boundary map into
the left side is injective. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.OriginalFaithfulTailCollar

open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalIncompressibleEndSurfaces
open OriginalLayerPolyhedron OriginalRelativeLayerSource OriginalClosedSideGeometry
open OriginalRootNormalMinimalCore MixedCoreGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O} {n : ℕ} {i : Index O}
  {b : surface (sequence O hO p hp n) i}

def leftFlatten (d : Result O hO p hp n i b) : C(leftSide d, d.state.core.carrier) :=
  ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def leftEmbed (d : Result O hO p hp n i b) : C(d.state.core.carrier, leftSide d) :=
  ⟨fun x => ⟨⟨x.val, d.state.core.inside x.property⟩, x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

theorem left_pathConnected (d : Result O hO p hp n i b) : IsPathConnected (leftSide d) :=
  (SimplicialComplex.isPathConnected_geometricSpace d.state.core.complex
    d.state.connected).preimage_coe d.state.core.inside

theorem outside_pathConnected (d : Result O hO p hp n i b) :
    IsPathConnected (leftSide d)ᶜ := by
  have hns : n < d.supportStage := lt_of_lt_of_le d.reference_late d.support_ge
  have ht := OriginalSaturatedEndComplement.coordinate_complement_pathConnected
    (sequence O hO p hp n) (sequence O hO p hp d.supportStage) hp
    (OriginalLayerExhaustion.strict_nested O hO p hp hns) i d.state.core.carrier
    (isPolyhedron_space d.state.core.complex).isClosed
    d.state.root_inside d.support d.saturated
  have he : (Subtype.val : endCoordinates (sequence O hO p hp n) i → R3Coordinates) ⁻¹'
      (endCoordinates (sequence O hO p hp n) i \ d.state.core.carrier) = (leftSide d)ᶜ := by
    ext x
    simp only [mem_preimage, mem_sdiff, mem_compl_iff, leftSide]
    exact and_iff_right x.property
  rw [← he]
  exact ht.preimage_coe sdiff_subset

theorem left_captures (d : Result O hO p hp n i b) :
    ∀ x : leftSide d, Function.Surjective
      (FundamentalGroup.map (subsetToAmbient (leftSide d)) x) := by
  intro x g
  obtain ⟨w, hw⟩ := (d.coordinate_bijective (leftFlatten d x)).2 g
  refine ⟨FundamentalGroup.map (leftEmbed d) (leftFlatten d x) w, ?_⟩
  have ht : FundamentalGroup.map (subsetToAmbient (leftSide d))
      (leftEmbed d (leftFlatten d x))
      (FundamentalGroup.map (leftEmbed d) (leftFlatten d x) w) =
        FundamentalGroup.map (ContinuousMap.inclusion d.state.core.inside)
          (leftFlatten d x) w := by
    induction w using Path.Homotopic.Quotient.ind with
    | mk q => rfl
  exact ht.trans hw

def leftBoundary (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space) :
    C(boundary d t, leftSide d) :=
  (leftEmbed d).comp (EssentialDiskGoal.boundaryComponentInclusion d.state.core.complex t)

theorem left_boundary_injective (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (x : boundary d t) :
    Function.Injective (FundamentalGroup.map (leftBoundary d t) x) := by
  apply ClosedSideCarrierFaithful.injective_map_of_postcompose
    (leftBoundary d t) (leftFlatten d)
    (EssentialDiskGoal.boundaryComponentInclusion d.state.core.complex t)
  · ext y
    rfl
  · exact d.biIncompressible.1 t x

def rightSide (d : Result O hO p hp n i b) :
    Set (endCoordinates (sequence O hO p hp n) i) := closure ((leftSide d)ᶜ)

/-- The relative closed tail avoids the ambient interior of the actual
core, so it maps literally into the exterior used by outer incompressibility. -/
theorem right_avoids_interior (d : Result O hO p hp n i b)
    {x : endCoordinates (sequence O hO p hp n) i} (hx : x ∈ rightSide d) :
    x.val ∉ interior d.state.core.carrier := by
  have hQ : x ∉ interior (leftSide d) := by
    change x ∈ closure ((leftSide d)ᶜ) at hx
    rwa [closure_compl] at hx
  intro hA
  have hsub : (Subtype.val : endCoordinates (sequence O hO p hp n) i → R3Coordinates) ⁻¹'
      interior d.state.core.carrier ⊆ leftSide d := by
    intro y hy
    change y.val ∈ d.state.core.carrier
    exact interior_subset hy
  exact hQ (interior_maximal hsub
    (isOpen_interior.preimage continuous_subtype_val) hA)

def rightToExterior (d : Result O hO p hp n i b) :
    C(rightSide d, ↥(endCoordinates (sequence O hO p hp n) i ∩
      (interior d.state.core.carrier)ᶜ)) :=
  ⟨fun x => ⟨x.val.val, x.val.property, right_avoids_interior d x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- This consumes only membership in the literal right side; the actual
cover construction supplies that membership from its frontier identity. -/
def rightBoundary (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hBQ : Set.range (ContinuousMap.inclusion (boundaryInside d t)) ⊆ rightSide d) :
    C(boundary d t, rightSide d) :=
  ⟨fun y => ⟨(ContinuousMap.inclusion (boundaryInside d t)) y, hBQ ⟨y, rfl⟩⟩,
    (ContinuousMap.inclusion (boundaryInside d t)).continuous.subtype_mk _⟩

theorem right_boundary_injective (d : Result O hO p hp n i b)
    (t : ConnectedComponents (boundaryComplex 3 d.state.core.complex).space)
    (hBQ : Set.range (ContinuousMap.inclusion (boundaryInside d t)) ⊆ rightSide d)
    (x : boundary d t) :
    Function.Injective (FundamentalGroup.map (rightBoundary d t hBQ) x) := by
  apply ClosedSideCarrierFaithful.injective_map_of_postcompose (rightBoundary d t hBQ) (rightToExterior d)
    (ExteriorBoundaryInjectivity.boundaryComponentExteriorInclusion
      d.state.core.complex d.state.core.manifold (by simp [R3Coordinates])
      (endCoordinates (sequence O hO p hp n) i) d.state.core.inside t)
  · ext y
    rfl
  · exact d.outer t x

end RauzyN4.OriginalFaithfulTailCollar

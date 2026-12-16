import RauzyN4.OriginalTwoSidedReduction

/-! Transport BOTH boundary injections to the SAME original spherical
end. No abstract group embedding replaces the actual inclusion into the
produced carrier and its literal original-side exterior. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalTwoSidedBoundaryMaps
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalCompactLayer OriginalLayerPolyhedron
open OriginalIncompressibleEndSurfaces OriginalClosedSideGeometry OriginalTwoSidedReduction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b)

def originalBoundary (j:ConnectedComponents (boundaryComplex 3 d.data.terminal.complex).space):Set SphereThree:=
  coordinateChart p '' (connectedComponentComplex (boundaryComplex 3 d.data.terminal.complex) j).space

def originalInsideSubset (j:ConnectedComponents (boundaryComplex 3 d.data.terminal.complex).space):
    originalBoundary C D i b d j⊆originalCarrier C D i b d:=
  image_mono ((ActualCoreComponents.component_subset _ j).trans
    (boundaryComplex_space_subset 3 d.data.terminal.complex))

theorem closed_exterior_image (hp:p∉O) :
    coordinateChart p '' (endCoordinates C i∩(interior d.data.terminal.carrier)ᶜ)=
      closedEndBranch C i∩(interior (originalCarrier C D i b d))ᶜ := by
  exact (Set.image_sdiff (coordinateChart_open p).injective
    (endCoordinates C i) (interior d.data.terminal.carrier)).trans
      (congrArg₂ (fun A B:Set SphereThree=>A∩Bᶜ) (end_image C hp i)
        (EmbeddedPLCoreCollar.image_interior (coordinateChart p) (coordinateChart_open p)
          d.data.terminal.carrier))

def originalOutsideSubset (hp:p∉O)
    (j:ConnectedComponents (boundaryComplex 3 d.data.terminal.complex).space):
    originalBoundary C D i b d j⊆closedEndBranch C i∩(interior (originalCarrier C D i b d))ᶜ :=
  (image_mono (ExteriorBoundaryInjectivity.boundaryComponent_subset_exterior
    d.data.terminal.complex d.data.terminal.manifold (by simp [R3Coordinates])
    (endCoordinates C i) d.data.terminal.inside j)).trans (closed_exterior_image C D i b d hp).subset

def originalInsideInclusion (j:ConnectedComponents (boundaryComplex 3 d.data.terminal.complex).space):
    C(originalBoundary C D i b d j,originalCarrier C D i b d):=
  ContinuousMap.inclusion (originalInsideSubset C D i b d j)

def originalOutsideInclusion (hp:p∉O)
    (j:ConnectedComponents (boundaryComplex 3 d.data.terminal.complex).space):
    C(originalBoundary C D i b d j,↥(closedEndBranch C i∩(interior (originalCarrier C D i b d))ᶜ)):=
  ContinuousMap.inclusion (originalOutsideSubset C D i b d hp j)

theorem original_both_boundary_maps_injective (hp:p∉O)
    (j:ConnectedComponents (boundaryComplex 3 d.data.terminal.complex).space)
    (x:originalBoundary C D i b d j) :
    Function.Injective (FundamentalGroup.map (originalInsideInclusion C D i b d j) x) ∧
    Function.Injective (FundamentalGroup.map (originalOutsideInclusion C D i b d hp j) x) := by
  let T:=d.data.terminal
  let B: Set R3Coordinates:=(connectedComponentComplex (boundaryComplex 3 T.complex) j).space
  have hBT:B⊆T.carrier:=(ActualCoreComponents.component_subset _ j).trans (boundaryComplex_space_subset 3 T.complex)
  have hBE:=ExteriorBoundaryInjectivity.boundaryComponent_subset_exterior T.complex T.manifold
    (by simp [R3Coordinates]) (endCoordinates C i) T.inside j
  constructor
  · exact EmbeddedInclusionFaithful.image_inclusion_injective (coordinateChart p)
      (coordinateChart_open p).isEmbedding hBT (d.data.two_sided.1 j) x
  · have hi:=EmbeddedInclusionFaithful.image_inclusion_injective (coordinateChart p)
      (coordinateChart_open p).isEmbedding hBE (d.data.two_sided.2 j)
    have transport (A:Set SphereThree)(hBA:originalBoundary C D i b d j⊆A)
        (he:A=closedEndBranch C i∩(interior (originalCarrier C D i b d))ᶜ)
        (h:∀y:originalBoundary C D i b d j,Function.Injective
          (FundamentalGroup.map (ContinuousMap.inclusion hBA) y)) :
        Function.Injective (FundamentalGroup.map (originalOutsideInclusion C D i b d hp j) x):=by
      subst A
      exact h x
    exact transport _ (image_mono hBE) (closed_exterior_image C D i b d hp) hi

end RauzyN4.OriginalTwoSidedBoundaryMaps

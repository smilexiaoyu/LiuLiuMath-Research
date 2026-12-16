import RauzyN4.ClosedSideCarrierFaithful
import RauzyN4.OriginalRootExtension

/-! The original full two-sided terminal, and every terminal component,
now inject into the SAME actual original closed end. All collar-extension
and exterior-retraction data are constructed, not supplied by the caller. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalClosedEndCarrier
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalLayerPolyhedron OriginalIncompressibleEndSurfaces OriginalRelativeLayerSource
open OriginalClosedSideGeometry OriginalTwoSidedReduction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b)

theorem root_in_terminal_frontier : rootCoordinates C i⊆frontier d.data.terminal.carrier := by
  obtain ⟨j,hj,_⟩:=d.data.root_protected
  rw [frontier_space_eq_boundaryComplex_space_of_finrank (by simp [R3Coordinates])
    d.data.terminal.complex d.data.terminal.manifold]
  exact hj.symm.subset.trans (ActualCoreComponents.component_subset _ j)

theorem original_coordinate_carrier_injective (hp:p∉O)(x:d.data.terminal.carrier) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion d.data.terminal.inside) x) := by
  obtain ⟨e⟩:=OriginalRootExtension.exists_original_extension C hp i
  exact ClosedSideCarrierFaithful.carrier_injective e (by simp [R3Coordinates]) d.data.terminal
    d.data.two_sided (root_in_terminal_frontier C D i b d) x

theorem original_coordinate_component_injective (hp:p∉O)
    (a:ConnectedComponents d.data.terminal.carrier)
    (x:(connectedComponentComplex d.data.terminal.complex a).space) :
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion
      ((ActualCoreComponents.component_subset d.data.terminal.complex a).trans d.data.terminal.inside)) x) := by
  obtain ⟨e⟩:=OriginalRootExtension.exists_original_extension C hp i
  exact ClosedSideCarrierFaithful.component_injective e (by simp [R3Coordinates]) d.data.terminal
    d.data.two_sided (root_in_terminal_frontier C D i b d) a x

def originalInclusion : C(originalCarrier C D i b d,closedEndBranch C i):=
  ContinuousMap.inclusion (terminal_inside_original_end C D i b d)

theorem original_carrier_injective (hp:p∉O)(x:originalCarrier C D i b d) :
    Function.Injective (FundamentalGroup.map (originalInclusion C D i b d) x) := by
  have hi:=EmbeddedInclusionFaithful.image_inclusion_injective (coordinateChart p)
    (coordinateChart_open p).isEmbedding d.data.terminal.inside
    (original_coordinate_carrier_injective C D i b d hp)
  have transfer (T:Set SphereThree)(hs:originalCarrier C D i b d⊆T)
      (he:T=closedEndBranch C i)
      (h:∀z:originalCarrier C D i b d,Function.Injective
        (FundamentalGroup.map (ContinuousMap.inclusion hs) z)) :
      Function.Injective (FundamentalGroup.map (originalInclusion C D i b d) x):=by
    subst T;exact h x
  exact transfer _ (image_mono d.data.terminal.inside) (end_image C hp i) hi

def originalComponent (a:ConnectedComponents d.data.terminal.carrier):Set SphereThree:=
  coordinateChart p '' (connectedComponentComplex d.data.terminal.complex a).space

def originalComponentInclusion (a:ConnectedComponents d.data.terminal.carrier):
    C(originalComponent C D i b d a,closedEndBranch C i):=
  ContinuousMap.inclusion ((image_mono (ActualCoreComponents.component_subset d.data.terminal.complex a)).trans
    (terminal_inside_original_end C D i b d))

theorem original_component_injective (hp:p∉O)(a:ConnectedComponents d.data.terminal.carrier)
    (x:originalComponent C D i b d a) :
    Function.Injective (FundamentalGroup.map (originalComponentInclusion C D i b d a) x) := by
  let hsub: (connectedComponentComplex d.data.terminal.complex a).space⊆endCoordinates C i:=
    (ActualCoreComponents.component_subset d.data.terminal.complex a).trans d.data.terminal.inside
  have hi:=EmbeddedInclusionFaithful.image_inclusion_injective (coordinateChart p)
    (coordinateChart_open p).isEmbedding hsub (original_coordinate_component_injective C D i b d hp a)
  have transfer (T:Set SphereThree)(hs:originalComponent C D i b d a⊆T)
      (he:T=closedEndBranch C i)
      (h:∀z:originalComponent C D i b d a,Function.Injective
        (FundamentalGroup.map (ContinuousMap.inclusion hs) z)) :
      Function.Injective (FundamentalGroup.map (originalComponentInclusion C D i b d a) x):=by
    subst T;exact h x
  exact transfer _ (image_mono hsub) (end_image C hp i) hi

theorem original_loop_homotopy_reflected (hp:p∉O)(x:originalCarrier C D i b d)(u v:Path x x) :
    (u.map (originalInclusion C D i b d).continuous).Homotopic
      (v.map (originalInclusion C D i b d).continuous) ↔ u.Homotopic v := by
  constructor
  · intro h
    apply Path.Homotopic.Quotient.eq.mp
    apply original_carrier_injective C D i b d hp x
    exact Path.Homotopic.Quotient.eq.mpr h
  · intro h
    exact h.map (originalInclusion C D i b d)

end RauzyN4.OriginalClosedEndCarrier

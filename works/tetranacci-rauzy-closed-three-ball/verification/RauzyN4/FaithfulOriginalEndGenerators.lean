import RauzyN4.OriginalClosedEndCarrier

/-! The SAME transported terminal factors that already generate the
original end are now faithful. This does NOT assert their free-product
independence or remove the supplementary actual handle loops. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.FaithfulOriginalEndGenerators
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalLayerPolyhedron OriginalIncompressibleEndSurfaces OriginalClosedSideGeometry
open OriginalTwoSidedReduction OriginalClosedEndCarrier
open MixedTraceCarriedLoops MixedTraceComponentSources RelativeInnerPresentation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _
variable {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
variable (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b)

theorem transported_factor_injective (hp:p∉O)(a:ConnectedComponents d.data.terminal.carrier) :
    Function.Injective (transportedMap (componentToAmbient d.data.terminal a)
      (d.data.anchors a) (d.data.connectors a)) :=
  (fundamentalGroupChangeBasepoint (d.data.connectors a)).injective.comp
    (original_coordinate_component_injective C D i b d hp a (d.data.anchors a))

def originalFactorMap (a:ConnectedComponents d.data.terminal.carrier) :=
  (FundamentalGroup.map (toOriginalEnd C i)
    (Set.inclusion d.source.inside ⟨b.val,d.source_eq.symm.subset b.property⟩)).comp
      (transportedMap (componentToAmbient d.data.terminal a) (d.data.anchors a) (d.data.connectors a))

theorem original_factor_injective (hp:p∉O)(a:ConnectedComponents d.data.terminal.carrier) :
    Function.Injective (originalFactorMap C D i b d a) :=
  (toOriginalEnd_pi1_bijective C hp i _).1.comp (transported_factor_injective C D i b d hp a)

theorem faithful_factors_and_complete_generation (hp:p∉O) :
    (∀a:ConnectedComponents d.data.terminal.carrier,Function.Injective (originalFactorMap C D i b d a)) ∧
    Subgroup.closure ((FundamentalGroup.map (toOriginalEnd C i)
      (Set.inclusion d.source.inside ⟨b.val,d.source_eq.symm.subset b.property⟩)) ''
      generators d.data.terminal _ d.data.anchors d.data.connectors d.data.loops)=⊤ :=
  ⟨original_factor_injective C D i b d hp,original_end_generation C D hp i b d⟩

end RauzyN4.FaithfulOriginalEndGenerators

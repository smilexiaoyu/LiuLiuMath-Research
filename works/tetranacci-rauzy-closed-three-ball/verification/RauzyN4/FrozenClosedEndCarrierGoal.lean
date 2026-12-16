import RauzyN4.OriginalRelativeTwoSidedCertified

/-! Frozen actual-object goal. The previously PRODUCED two-sided terminal
must inject as a WHOLE carrier into its SAME original closed end, at every
original basepoint; the input is not a new abstract injection hypothesis. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.ClosedEndCarrierGoal
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalLayerPolyhedron OriginalIncompressibleEndSurfaces OriginalTwoSidedReduction
set_option autoImplicit false
set_option Elab.async false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

def FrozenOriginalClosedEndCarrierInjection : Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b),
    ∀x:d.data.terminal.carrier,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion d.data.terminal.inside) x)

def FrozenOriginalClosedEndComponentInjection : Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)
    (C D:EndSurfaceCore O hO p)(i:Index O)(b:coordinateCarrier C D i)(d:Reduction C D i b),
    ∀a:ConnectedComponents d.data.terminal.carrier,
    ∀x:(connectedComponentComplex d.data.terminal.complex a).space,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion
        ((ActualCoreComponents.component_subset d.data.terminal.complex a).trans d.data.terminal.inside)) x)

end RauzyN4.ClosedEndCarrierGoal

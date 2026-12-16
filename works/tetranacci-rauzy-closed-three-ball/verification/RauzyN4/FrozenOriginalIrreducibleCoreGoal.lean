import RauzyN4.OriginalCavityCore

/-! The quantified ORIGINAL terminal-domain result. Sphere-filling of the
entire repaired core and actual target generation are produced after a
uniform threshold. No end injectivity or completion is an input. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalIrreducibleCoreGoal
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents OriginalLayerPolyhedron
open OriginalRetractiveLayer PolyhedralGeneratorGoal RelativeNeighborhoodGoal
open OriginalNeighborhoodGoal RelativeCavityPL GeometricEngulfingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

def DomainData (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(M:ℕ):Prop:=
  ∀m:ℕ,M ≤ m → ∃N:ℕ,m < N ∧ ∀n:ℕ,N ≤ n → ∀i:Index O,
    let C:=sequence O hO p hp m
    let D:=sequence O hO p hp n
    ∀b:coordinateCarrier C D i,∃(d:Reduction C D i b)(R:Realization d.data)
      (T:Neighborhood R.carrier d.source.carrier univ)(H:Filled d.source.carrier T.complex),
        OriginalCavityCore.Facts C D i b d R T H ∧
        OriginalRetainedLayerGoal.RetainedOriginalData C D i b d.toRetained.toReduction

def FrozenTerminalCoreRepair:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ChartwiseSphereFilling O → ¬BallEngulfing O p → ∃M:ℕ,DomainData O hO p hp M

end RauzyN4.OriginalIrreducibleCoreGoal

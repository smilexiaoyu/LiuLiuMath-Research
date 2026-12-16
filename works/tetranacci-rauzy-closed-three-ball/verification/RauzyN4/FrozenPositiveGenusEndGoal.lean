import RauzyN4.OriginalSurfaceEssentiality

/-! Exact positive-genus target. The genus is computed from the ACTUAL
finite original surface complex, not from an unbound abstract group model. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PositiveGenusEndGoal
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents GeometricEngulfingGoal
open ObstructedEssentialEndGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

def PositiveGenusCore {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
    (C:EndSurfaceCore O hO p):Prop:=
  ∀i:Index O,IsOrientable 2 (surfaceComplex C i) ∧
    SimplicialComplex.faceEulerChar (surfaceComplex C i).toPreAbstractSimplicialComplex ≤ 0 ∧
    2 ≤ DifferentialGeometry.Homology.bettiOne (surfaceComplex C i).space

def FrozenObstructedPositiveGenusEnds:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ChartwiseSphereFilling O → ¬BallEngulfing O p →
    ∃N:ℕ,∀n:ℕ,N ≤ n → PositiveGenusCore (sequence O hO p hp n)

end RauzyN4.PositiveGenusEndGoal

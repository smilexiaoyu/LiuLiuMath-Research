import RauzyN4.BallCompletionReduction

/-! Exact ORIGINAL remaining-branch targets. These refer to the previously
produced selected surfaces, not newly chosen comparison surfaces. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.ObstructedEssentialEndGoal
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces GeometricEngulfingGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
local instance : DecidableEq R3Coordinates:=Classical.decEq _

def surfaceComplex {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
    (C:EndSurfaceCore O hO p)(i:Index O):Geometry.SimplicialComplex ℝ R3Coordinates:=
  connectedComponentComplex (boundaryComplex 3 C.complex) (surfaceIndex C i)

def EssentialEndCore {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
    (C:EndSurfaceCore O hO p):Prop:=
  ∀i:Index O,¬IsPLSphere 2 (surfaceComplex C i).space ∧
    (∀b:surface C i,Nontrivial (FundamentalGroup (surface C i) b)) ∧
    (∀b:surface C i,Nontrivial (FundamentalGroup (closedEndBranch C i) (surfaceToBranch C i b)))

def FrozenObstructedEssentialEnds:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ChartwiseSphereFilling O → ¬BallEngulfing O p →
    ∃N:ℕ,∀n:ℕ,N ≤ n → EssentialEndCore (sequence O hO p hp n)

def FrozenCofinalSphericalEndsComplete:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ChartwiseSphereFilling O →
    (∀N:ℕ,∃n:ℕ,N ≤ n ∧ ∃i:Index O,IsPLSphere 2 (surfaceComplex (sequence O hO p hp n) i).space) →
    CompletionBoundaryCharts.HasBoundaryCompletion O

end RauzyN4.ObstructedEssentialEndGoal

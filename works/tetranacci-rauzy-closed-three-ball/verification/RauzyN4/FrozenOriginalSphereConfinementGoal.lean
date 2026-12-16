import RauzyN4.OriginalEndFreeRelationCertified

/-! Exact original geometric targets. The nontrivial ambient pi1 branch is
explicit; the simply-connected branch is NOT claimed solved. All spheres
and filling balls are ordinary PL in the original fixed omitted-point chart. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalSphereConfinementGoal
open R148ActualSphereCompactification
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalFiniteTails FiniteCapDecomposition
set_option autoImplicit false
set_option Elab.async false

def AllFillingsConfined (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)
    (C:EndSurfaceCore O hO p):Prop:=
  ∀i:Index O,∀B:Set stablePlane,IsCompact B →
    IsPLBall 3 (planeEuclideanHomeomorph '' B) → chartMap p '' B⊆O →
    chartMap p '' frontier B⊆tail O C.carrier i → chartMap p '' B⊆tail O C.carrier i

def TailSphereFilling (O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)
    (C:EndSurfaceCore O hO p):Prop:=
  ∀i:Index O,∀S:Set stablePlane,IsPLSphere 2 (planeEuclideanHomeomorph '' S) →
    chartMap p '' S⊆tail O C.carrier i →
    ∃B:Set stablePlane,IsCompact B ∧ frontier B=S ∧
      IsPLBall 3 (planeEuclideanHomeomorph '' B) ∧ chartMap p '' B⊆tail O C.carrier i

def FrozenOriginalSphereConfinement : Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(b:O),
    Nontrivial (FundamentalGroup O b) →
    ∃N:ℕ,∀n:ℕ,N≤n → AllFillingsConfined O hO p (sequence O hO p hp n)

def FrozenOriginalTerminalTailFilling : Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(b:O),
    ChartwiseSphereFilling O →
    Subsingleton (FundamentalGroup O b) ∨
      ∃N:ℕ,∀n:ℕ,N≤n → TailSphereFilling O hO p (sequence O hO p hp n)

end RauzyN4.OriginalSphereConfinementGoal

import RauzyN4.OriginalSphereConfinementCertified

/-! Freeze a GEOMETRIC alternative for the same original domain and chart.
No nontrivial-pi1 premise is permitted. Ball exhaustions are actual subsets
with strict nesting and compact cofinality, not asserted completions. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.GeometricEngulfingGoal
open FiniteCapDecomposition
open R148ActualSphereCompactification SphericalCoreDomains OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalSphereConfinementGoal OriginalLateLayerFillingGoal
set_option autoImplicit false
set_option Elab.async false

def BallEngulfing (O:Set SphereThree)(p:SphereThree):Prop:=
  ∀K:Set SphereThree,IsCompact K → K⊆O →
    ∃B:Set stablePlane,IsCompact B ∧ IsPLBall 3 (planeEuclideanHomeomorph '' B) ∧
      K⊆chartMap p '' B ∧ chartMap p '' B⊆O

structure OriginalBallExhaustion (O:Set SphereThree)(p:SphereThree) where
  ball:ℕ→Set stablePlane
  compact:∀n,IsCompact (ball n)
  pl:∀n,IsPLBall 3 (planeEuclideanHomeomorph '' ball n)
  inside:∀n,chartMap p '' ball n⊆O
  nested:∀n,chartMap p '' ball n⊆interior (chartMap p '' ball (n+1))
  cofinal:∀K:Set SphereThree,IsCompact K → K⊆O →
    ∃n,K⊆interior (chartMap p '' ball n)

def PersistentBallObstruction (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(N:ℕ):Prop:=
  ∀n:ℕ,N ≤ n → ∀B:Set stablePlane,IsCompact B →
    IsPLBall 3 (planeEuclideanHomeomorph '' B) → chartMap p '' B⊆O →
      ¬(sequence O hO p hp n).carrier⊆chartMap p '' B

def FrozenOriginalEngulfingDichotomy:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    Nonempty (OriginalBallExhaustion O p) ∨
      ∃N:ℕ,PersistentBallObstruction O hO p hp N ∧
        ∀n:ℕ,N ≤ n → AllFillingsConfined O hO p (sequence O hO p hp n)

def FrozenOriginalTerminalGeometricAlternative:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    ChartwiseSphereFilling O →
    Nonempty (OriginalBallExhaustion O p) ∨
      ∃N:ℕ,∀m:ℕ,N ≤ m →
        TailSphereFilling O hO p (sequence O hO p hp m) ∧
        ∀n:ℕ,m < n → LayerSphereFilling
          (sequence O hO p hp m) (sequence O hO p hp n)

end RauzyN4.GeometricEngulfingGoal

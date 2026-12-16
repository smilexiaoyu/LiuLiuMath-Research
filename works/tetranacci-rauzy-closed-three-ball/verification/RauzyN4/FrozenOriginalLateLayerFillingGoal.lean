import RauzyN4.FrozenOriginalSphereConfinementGoal

/-! Stronger independent geometric target: all sufficiently late genuine
compact PL interlayers fill EVERY interior ordinary PL sphere INSIDE THE
SAME layer interior. No product recognition or compactification is assumed. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalLateLayerFillingGoal
open R148ActualSphereCompactification SphericalCoreDomains FiniteCapDecomposition
open OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion OriginalComplementComponents
set_option autoImplicit false
set_option Elab.async false

def LayerSphereFilling {O:Set SphereThree}{hO:ControlledDomain O}{p:SphereThree}
    (C D:EndSurfaceCore O hO p):Prop:=
  ∀i:Index O,∀S:Set stablePlane,IsPLSphere 2 (planeEuclideanHomeomorph '' S) →
    chartMap p '' S⊆interior (OriginalCompactLayer.carrier C D i) →
    ∃B:Set stablePlane,IsCompact B ∧ frontier B=S ∧
      IsPLBall 3 (planeEuclideanHomeomorph '' B) ∧
      chartMap p '' B⊆interior (OriginalCompactLayer.carrier C D i)

def FrozenOriginalLateLayerSphereFilling:Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O)(b:O),
    ChartwiseSphereFilling O → Nontrivial (FundamentalGroup O b) →
    ∃N:ℕ,∀m:ℕ,N ≤ m → ∀n:ℕ,m < n →
      LayerSphereFilling (sequence O hO p hp m) (sequence O hO p hp n)

end RauzyN4.OriginalLateLayerFillingGoal

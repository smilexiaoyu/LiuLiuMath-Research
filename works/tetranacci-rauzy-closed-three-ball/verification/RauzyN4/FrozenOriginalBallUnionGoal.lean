import RauzyN4.OriginalGeometricEndAlternativeCertified

/-! Independent original-object targets. The ball-exhaustion is the
previously produced original data, not a replacement proxy. Brown's
monotone-union theorem or a shell/annulus theorem is NOT an input. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.OriginalBallUnionGoal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open SphericalCoreDomains GeometricEngulfingGoal CompletionBoundaryCharts
set_option autoImplicit false
set_option Elab.async false

def FrozenOriginalBallUnionHomeomorph : Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    OriginalBallExhaustion O p → Nonempty (O≃ₜEuclideanSpace ℝ (Fin 3))

def FrozenOriginalBallBoundaryCompletion : Prop:=
  ∀(O:Set SphereThree)(hO:ControlledDomain O)(p:SphereThree)(hp:p∉O),
    OriginalBallExhaustion O p → HasBoundaryCompletion O

end RauzyN4.OriginalBallUnionGoal

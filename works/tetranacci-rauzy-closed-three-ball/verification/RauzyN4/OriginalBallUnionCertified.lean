import RauzyN4.OriginalBallUnion
import RauzyN4.StandardBallCompletion

/-! The actual previous ball-exhaustion branch is now completed: the
ORIGINAL domain is homeomorphic to R3 and has a genuine compact closed
three-ball completion with all half-space boundary charts. The other
geometric branch and the full TerminalCompletion theorem remain separate. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalBallUnionCertified
open SphericalCoreDomains GeometricEngulfingGoal OriginalBallUnionGoal
open CompletionGluing CompletionBoundaryCharts
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
abbrev E:=EuclideanSpace ℝ (Fin 3)

theorem original_frozen_homeomorphism:FrozenOriginalBallUnionHomeomorph:=
  OriginalBallUnion.original_frozen_homeomorph_goal

theorem original_frozen_boundary_completion:FrozenOriginalBallBoundaryCompletion:=by
  intro O hO p hp e
  obtain ⟨h⟩:=original_frozen_homeomorphism O hO p hp e
  exact StandardBallCompletion.transport_completion h

def actualHomeomorph (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(e:OriginalBallExhaustion O p):O≃ₜE:=
  Classical.choice (original_frozen_homeomorphism O hO p hp e)

def actualCompletion (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(e:OriginalBallExhaustion O p):Completion O:=
  StandardBallCompletion.completion.along (actualHomeomorph O hO p hp e)

theorem actual_boundary_charts (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(e:OriginalBallExhaustion O p):
    BoundaryCharts halfInterior (actualCompletion O hO p hp e):=
  boundaryCharts_along halfInterior StandardBallCompletion.completion
    (actualHomeomorph O hO p hp e) StandardBallCompletion.boundary_charts

theorem actual_carrier_is_standard_closed_ball (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(e:OriginalBallExhaustion O p):
    (actualCompletion O hO p hp e).Carrier=StandardBallCharts.ClosedCell 3:=rfl

theorem actual_core_is_full_ball_interior (O:Set SphereThree)(hO:ControlledDomain O)
    (p:SphereThree)(hp:p∉O)(e:OriginalBallExhaustion O p):
    (actualCompletion O hO p hp e).core={x:StandardBallCharts.ClosedCell 3|‖x.val‖<1}:=by
  change range (StandardBallCompletion.root ∘ actualHomeomorph O hO p hp e)=_
  rw [range_comp,(actualHomeomorph O hO p hp e).surjective.range_eq,image_univ]
  exact StandardBallCompletion.range_root

end RauzyN4.OriginalBallUnionCertified

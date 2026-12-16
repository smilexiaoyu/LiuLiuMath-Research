import RauzyN4.FrozenRelativeInnerCoreGoal

/-! Stronger independently frozen target: U need not be open. Every actual
record, prism, component, connector and reconstruction loop stays in the
prescribed original carrier. No terminal state or extra injection is input. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.ClosedCarrierRelativeGoal
open MixedCoreGoal RelativeInnerCoreGoal
set_option autoImplicit false
set_option Elab.async false
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def FrozenClosedCarrierRelativeInnerCore : Prop :=
  ∀(U:Set E)(hdim:Module.finrank ℝ E=3)(S:Set E)(C:MultiCoreIn U),Protected S C →
    ∃(n:ℕ)(T:MultiCoreIn U),
      ActualMixedTrace C T n ∧ T.carrier⊆C.carrier ∧ Protected S T ∧
      InnerIncompressible T ∧ n+cost T≤cost C ∧
      ∃V:Set E,IsOpen V ∧ S⊆V ∧ T.carrier∩V=C.carrier∩V

end RauzyN4.ClosedCarrierRelativeGoal

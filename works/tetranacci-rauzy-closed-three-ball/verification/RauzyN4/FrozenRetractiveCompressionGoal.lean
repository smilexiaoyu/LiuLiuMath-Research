import RauzyN4.RetainedCompressionContinuation

/-! Freeze the actual topological output, not an assumed factor injection.
Every retained piece must retract from the SAME original source carrier.
The closed prescribed ambient is allowed. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RetractiveCompressionGoal
open MixedCoreGoal RelativeInnerCoreGoal BoundaryDeletionRetention
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{U:Set E}

structure ComponentRetractions (A T:MultiCoreIn U):Prop where
  subset:T.carrier⊆A.carrier
  retract:∀c:ConnectedComponents T.carrier,
    ∃r:C(A.carrier,(connectedComponentComplex T.complex c).space),
      Function.LeftInverse r (Set.inclusion ((ActualCoreComponents.component_subset T.complex c).trans subset))

def FrozenShrinkingStepRetractions:Prop:=
  ∀(U:Set E)(A T:MultiCoreIn U),ActualComponentMixedStep T A →
    T.carrier⊆A.carrier → ComponentRetractions A T

def FrozenRetainedRetractiveTermination:Prop:=
  ∀(U:Set E)(hdim:Module.finrank ℝ E=3)(S:Set E)(A:MultiCoreIn U),Protected S A →
    ∃(n:ℕ)(T:MultiCoreIn U),ActualMixedTrace A T n ∧ Retains A.carrier T.carrier ∧
      ComponentRetractions A T ∧ Protected S T ∧ InnerIncompressible T ∧
      n+cost T≤cost A ∧ ∃V:Set E,IsOpen V ∧ S⊆V ∧ T.carrier∩V=A.carrier∩V

end RauzyN4.RetractiveCompressionGoal

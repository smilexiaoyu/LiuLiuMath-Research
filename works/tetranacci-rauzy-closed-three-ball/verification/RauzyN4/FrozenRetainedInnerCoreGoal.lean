import RauzyN4.OriginalCrossStageCertified
import RauzyN4.BoundaryDeletionRetention

/-! Independent retained-filling target. Input is the actual existing
finite carrier and its protected boundary. Output is a genuine old mixed
trace plus NEW same-filling retention, not an added terminal hypothesis. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RetainedInnerCoreGoal
open MixedCoreGoal RelativeInnerCoreGoal BoundaryDeletionRetention
set_option autoImplicit false
set_option Elab.async false
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]

def FrozenRelativeRetainedInnerCore:Prop:=
  ∀(U:Set E)(hdim:Module.finrank ℝ E=3)(S:Set E)(C:MultiCoreIn U),Protected S C →
    ∃(n:ℕ)(T:MultiCoreIn U),ActualMixedTrace C T n ∧ Retains C.carrier T.carrier ∧
      Protected S T ∧ InnerIncompressible T ∧ n+cost T≤cost C ∧
      ∃V:Set E,IsOpen V ∧ S⊆V ∧ T.carrier∩V=C.carrier∩V

end RauzyN4.RetainedInnerCoreGoal

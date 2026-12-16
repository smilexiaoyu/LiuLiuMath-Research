import RauzyN4.OriginalEndPi1Certified

/-! Frozen relative interior-compression endpoint. An original boundary
component that already injects in the original core must survive as the
SAME subset and with its literal inclusion. All cut components are kept.
The output is inner-incompressible, NOT bi-incompressible or a completion. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeInnerCoreGoal
open MixedCoreGoal
set_option autoImplicit false
set_option Elab.async false
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Protected (S:Set E) {U:Set E} (C:MultiCoreIn U) : Prop :=
  ∃j:ConnectedComponents (boundaryComplex 3 C.complex).space,
    (connectedComponentComplex (boundaryComplex 3 C.complex) j).space=S ∧
      ∀b:(connectedComponentComplex (boundaryComplex 3 C.complex) j).space,
        Function.Injective (FundamentalGroup.map (EssentialDiskGoal.boundaryComponentInclusion C.complex j) b)

def FrozenRelativeInnerCore : Prop :=
  ∀(U:Set E),IsOpen U → ∀hdim:Module.finrank ℝ E=3,
  ∀(S:Set E)(C:MultiCoreIn U),Protected S C →
    ∃(n:ℕ)(T:MultiCoreIn U),
      ActualMixedTrace C T n ∧ T.carrier⊆C.carrier ∧
      Protected S T ∧ InnerIncompressible T ∧ n+cost T≤cost C ∧
      ∃V:Set E,IsOpen V ∧ S⊆V ∧ T.carrier∩V=C.carrier∩V

end RauzyN4.RelativeInnerCoreGoal

import RauzyN4.OriginalRelativeEndCertified

/-! Independently fixed relative two-sided goal. U is the SAME closed side
in an open ambient V, with an actual protected boundary S. The separation
data and root injection are ordinary topological inputs, not compactification
or a supplied disk/trace. They are proved for original ends by consumers. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeClosedSideGoal
open MixedCoreGoal RelativeInnerCoreGoal
set_option autoImplicit false
set_option Elab.async false
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure ClosedSide (V U S:Set E) : Prop where
  ambient_open:IsOpen V
  inside:U⊆V
  root_closed:IsClosed S
  root_inside:S⊆U
  inner_open:IsOpen (U∩Sᶜ)
  outer_open:IsOpen (V∩Uᶜ)
  root_injective:∀b:S,Function.Injective
    (FundamentalGroup.map (ContinuousMap.inclusion root_inside) b)

def FrozenRelativeTwoSidedGoal : Prop :=
  ∀(V U S:Set E),ClosedSide V U S → ∀hdim:Module.finrank ℝ E=3,
    ∀C:MultiCoreIn U,Protected S C →
      ∃(n:ℕ)(T:MultiCoreIn U),ActualMixedTrace C T n ∧ Protected S T ∧
        BiIncompressible hdim T ∧ n+cost T≤cost C ∧
        ∃W:Set E,IsOpen W ∧ S⊆W ∧ T.carrier∩W=C.carrier∩W

end RauzyN4.RelativeClosedSideGoal

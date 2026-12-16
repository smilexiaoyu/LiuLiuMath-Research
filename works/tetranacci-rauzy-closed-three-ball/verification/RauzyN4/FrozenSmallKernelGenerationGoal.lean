import RauzyN4.OriginalGridRelators

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.SmallKernelGenerationGoal
open DifferentialGeometry.Topology
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
set_option autoImplicit false
set_option Elab.async false

/-- Defined independently of any grid: actual small open-side loops, actually
nullhomotopic in the SAME fixed N, with actual anchor paths in A. -/
def smallKernelRelators (inside : Bool) (O : Set Space3)
    (a : ↥(openSide inside ∩ O)) (ε : ℝ) :
    Set (FundamentalGroup ↥(openSide inside ∩ O) a) :=
  {g | ∃ (b : ↥(openSide inside ∩ O)) (q : Path b b) (β : Path a b)
      (c : ↥(closedSide inside ∩ O)),
      (∀ t : unitInterval, dist (q t : Space3) (c : Space3) < ε) ∧
      (q.map (localInclusion inside O).continuous).Homotopic
        (Path.refl (localInclusion inside O b)) ∧
      g = fundamentalGroupChangeBasepoint β (Path.Homotopic.Quotient.mk q)}

def AllScaleKernelNormalGenerationGoal : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ (a : ↥(openSide inside ∩ O)) (ε : ℝ), 0 < ε →
    localKernel inside O a = Subgroup.normalClosure (smallKernelRelators inside O a ε)

end RauzyN4.SmallKernelGenerationGoal

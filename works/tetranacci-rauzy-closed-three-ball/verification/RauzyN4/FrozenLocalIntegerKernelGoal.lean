import RauzyN4.FrozenMappedComponentFillingGoal

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.LocalIntegerKernelGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
set_option autoImplicit false
set_option Elab.async false

def ballInclusion (U : Set Space3) (p : Space3) {r s : ℝ} (hrs : r ≤ s) :
    C(↥(U ∩ Metric.ball p r), ↥(U ∩ Metric.ball p s)) :=
  ⟨Set.inclusion (inter_subset_inter_right U (Metric.ball_subset_ball hrs)), continuous_inclusion _⟩

/-- This is an EXPLICIT unpaid input for the original open side: the literal
integer H1 map between nested actual side balls vanishes. No disk filling,
component chain, perfect kernel or replacement source is assumed here. -/
def LocalIntegerH1At (U : Set Space3) (p : Space3) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ r : ℝ, 0 < r ∧ ∃ hrs : r ≤ s,
    integralSingularHomologyMap 1 (ballInclusion U p hrs) = 0

/-- Reduction theorem, NOT an unconditional original-kernel perfection claim.
All auxiliary chain/source/component and geometric witnesses are outputs of
the proof; the local integer homology hypothesis remains visible. -/
def KernelPerfectionFromLocalIntegerH1Goal : Prop :=
  ∀ inside : Bool,
    (∀ p ∈ closedSide inside, LocalIntegerH1At (openSide inside) p) →
    ∀ O : Set Space3, IsOpen O → ∀ a : ↥(openSide inside ∩ O),
      (commutator (localKernel inside O a)).map (localKernel inside O a).subtype =
        localKernel inside O a

end RauzyN4.LocalIntegerKernelGoal

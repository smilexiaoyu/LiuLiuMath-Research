import RauzyN4.FrozenLocalIntegerKernelGoal

noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.BoundaryIntegerKernelGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open LocalIntegerKernelGoal
set_option autoImplicit false
set_option Elab.async false

/-- Precisely the remaining original-boundary homology producer. This file
DEFINES the obligation; it does not assert it is proved. -/
def OriginalBoundaryIntegerH1 : Prop :=
  ∀ (inside : Bool) (p : Space3), p ∈ euclideanBoundary →
    LocalIntegerH1At (openSide inside) p

/-- Interior points are no longer hypotheses. All local integer H1, chain
restriction, compact control and original kernel identities are consumed
with their literal original spaces and maps. -/
def BoundaryIntegerH1SufficesGoal : Prop :=
  ∀ (inside : Bool),
    (∀ p ∈ euclideanBoundary, LocalIntegerH1At (openSide inside) p) →
    ∀ O : Set Space3, IsOpen O → ∀ a : ↥(openSide inside ∩ O),
      (commutator (localKernel inside O a)).map (localKernel inside O a).subtype =
        localKernel inside O a

end RauzyN4.BoundaryIntegerKernelGoal

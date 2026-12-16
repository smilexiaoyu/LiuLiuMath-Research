import RauzyN4.OriginalDiskReplacement
import DifferentialGeometry.Topology.Homology.HurewiczOneKernel
import Mathlib.GroupTheory.Commutator.Basic

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.SameKernelCommutatorGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
set_option autoImplicit false
set_option Elab.async false

/-- The literal kernel at the SAME fixed original local anchor. -/
def localKernel (inside : Bool) (O : Set Space3) (a : ↥(openSide inside ∩ O)) :
    Subgroup (FundamentalGroup ↥(openSide inside ∩ O) a) :=
  (FundamentalGroup.map (localInclusion inside O) a).ker

/-- The only filling input is an actual integral 2-chain in the replacement
source, whose boundary is the original parameterized loop chain. No surface
word relation, nullhomotopy of the whole replacement or kernel membership of
its generators is an input. Those are paid by the geometric and chain proofs.
This does NOT assert existence of replacement sources or bounding chains. -/
def OriginalSameKernelCommutatorGoal : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ D : C(PathDisk.Disk, ↥(closedSide inside ∩ O)),
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
      (r : C(X, PathDisk.Disk)) (h : C(X, ↥(openSide inside ∩ O))),
      (∀ x, dist (h x : Space3) (D (r x) : Space3) < δ) →
      ∀ (x : X) (p : Path x x) (c : (integralSingularChains X).X 2),
        (integralSingularChains X).d 2 1 c = integralPathChain p →
        ∀ (a : ↥(openSide inside ∩ O)) (β : Path a (h x)),
          fundamentalGroupChangeBasepoint β
            (FundamentalGroup.map h x (Path.Homotopic.Quotient.mk p)) ∈
              (commutator (localKernel inside O a)).map (localKernel inside O a).subtype

end RauzyN4.SameKernelCommutatorGoal

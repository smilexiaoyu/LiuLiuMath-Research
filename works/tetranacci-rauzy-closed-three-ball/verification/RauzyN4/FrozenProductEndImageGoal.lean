import RauzyN4.FrozenEndImageFillingGoal
import RauzyN4.EndInclusionFactorization

/-! Separate frozen consumer target: compactification and product coordinates
are explicit hypotheses. Surface groups are NOT silently assumed good. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ProductEndImageGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
open EndImageFillingGoal CompletionGluing
set_option autoImplicit false
set_option Elab.async false

def FrozenProductEndImageFillingGoal : Prop :=
  ∀ (inside : Bool) (V O : Set Space3), IsOpen V →
    ∀ hVO : V ⊆ O,
    ∀ (c : Completion ↥(openSide inside ∩ O)) (Eend : Set c.Carrier),
    ∀ hcapture : ∀ a : ↥(openSide inside ∩ V),
      c.inclusion (sideInclusion inside hVO a) ∈ Eend,
    ∀ (S : Type) [TopologicalSpace S]
      (e : ↥(c.inclusion ⁻¹' Eend) ≃ₜ (ℝ × S)),
      (∀ s : S, NoPerfectSubgroups (FundamentalGroup S s)) →
      KernelImageZero inside hVO ∧
      ∀ p : ↥(closedSide inside ∩ V),
        ∃ delta : ℝ, 0 < delta ∧
          ∀ f : C(PathDisk.Sphere, Space3),
            Set.range f ⊆ openSide inside ∩ Metric.ball (p : Space3) delta →
            ∃ F : C(PathDisk.Disk, Space3),
              F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
              Set.range F ⊆ openSide inside ∩ O

/-- Exact replacement obligation, compared against the literal M1 conclusion. -/
def FrozenLocalFactorizationEquivalenceGoal : Prop :=
  LocalGoodFactorizations ↔ OriginalTwoSidedM1

end RauzyN4.ProductEndImageGoal

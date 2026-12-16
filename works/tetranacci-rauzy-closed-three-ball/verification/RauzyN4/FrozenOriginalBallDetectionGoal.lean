import RauzyN4.FrozenEndImageFillingGoal

/-! Unconditional original-geometry target: one source radius is chosen
before BOTH sides, all basepoints, all target groups and all detectors.
The inclusion itself is not asserted trivial. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalBallDetectionGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal EndImageFillingGoal
set_option autoImplicit false
set_option Elab.async false

def UniformOriginalBallDetectionGoal : Prop :=
  ∀ p : Space3, p ∈ euclideanBoundary →
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧ ∃ hde : delta ≤ epsilon,
        ∀ (inside : Bool) (a : ↥(openSide inside ∩ Metric.ball p delta))
          (G : Type) [Group G], NoPerfectSubgroups G →
          ∀ chi : FundamentalGroup ↥(openSide inside ∩ Metric.ball p epsilon)
            (sideInclusion inside (Metric.ball_subset_ball hde) a) →* G,
            chi.comp (FundamentalGroup.map
              (sideInclusion inside (Metric.ball_subset_ball hde)) a) = 1

end RauzyN4.OriginalBallDetectionGoal

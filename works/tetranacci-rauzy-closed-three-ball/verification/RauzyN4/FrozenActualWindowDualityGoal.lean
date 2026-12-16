import RauzyN4.ActualComplementWindows

noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.ActualWindowDualityGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
open ActualComplementWindows IntegralComplementRestriction
set_option autoImplicit false
set_option Elab.async false

/-- Both arrows are the original, fixed-radius maps. The ambient chart,
closed sets and induced neighborhood restriction were defined independently. -/
def OriginalWindowZeroDetectionGoal : Prop :=
  ∀ (p : Space3) (r s : ℝ) (hrs : r ≤ s),
    integralSingularHomologyMap 1 (windowInclusion p hrs) = 0 ↔
      restrict (removed_mono p hrs) 1 = 0

/-- The whole side is retained, even if its intersection with the ball has
many components. No connectedness or nonemptiness assumption is added. -/
def OriginalSideRestrictionGoal : Prop :=
  ∀ (p : Space3) (r s : ℝ) (hrs : r ≤ s),
    integralSingularHomologyMap 1 (windowInclusion p hrs) = 0 → ∀ inside : Bool,
      integralSingularHomologyMap 1
        (LocalIntegerKernelGoal.ballInclusion (openSide inside) p hrs) = 0

/-- The remaining explicit closed-cover/cohomology obligation. This
definition does not assert the neighborhood restriction vanishes. -/
def OriginalBoundaryNeighborhoodRestriction : Prop :=
  ∀ (p : Space3), p ∈ euclideanBoundary → ∀ s : ℝ, 0 < s →
    ∃ r : ℝ, 0 < r ∧ ∃ hrs : r ≤ s, restrict (removed_mono p hrs) 1 = 0

def BoundaryRestrictionSufficesGoal : Prop :=
  OriginalBoundaryNeighborhoodRestriction → BoundaryIntegerKernelGoal.OriginalBoundaryIntegerH1

end RauzyN4.ActualWindowDualityGoal

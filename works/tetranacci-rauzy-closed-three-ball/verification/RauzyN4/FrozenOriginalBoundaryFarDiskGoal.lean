import RauzyN4.BoundaryIntegerKernelCertified

noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.BoundaryFarDiskGoal
open R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false

/-- A genuine compact contractible far-boundary carrier, with one positive
separation chosen before every source point and the entire contraction.
No collar or ambient tameness is asserted. -/
def OriginalBoundaryFarDiskGoal : Prop :=
  ∀ (p : Space3), p ∈ euclideanBoundary → ∀ s : ℝ, 0 < s →
    ∃ r : ℝ, 0 < r ∧ r ≤ s ∧
    ∃ K : Set Space3, IsCompact K ∧
      K ⊆ euclideanBoundary \ Metric.ball p r ∧
      euclideanBoundary \ Metric.ball p s ⊆ K ∧
      ∃ R : ℝ, 0 < R ∧
        Nonempty (K ≃ₜ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)) ∧
        ∃ c : K, Nonempty ((ContinuousMap.id K).Homotopy (ContinuousMap.const K c))

end RauzyN4.BoundaryFarDiskGoal

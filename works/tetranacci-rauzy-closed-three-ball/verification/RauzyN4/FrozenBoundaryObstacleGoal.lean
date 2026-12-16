import RauzyN4.OriginalBoundaryFarDisk

noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.BoundaryObstacleGoal
open R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false

/-- Actual closed cover for the complement-duality argument, retaining its
whole intersection. Every ambient open cover has a smaller open cover whose
intersection induces zero on the original reduced INTEGER H0. -/
def OriginalBoundaryObstacleGoal : Prop :=
  ∀ (p : Space3), p ∈ euclideanBoundary → ∀ s : ℝ, 0 < s →
    ∃ r : ℝ, 0 < r ∧ r ≤ s ∧ ∃ K E : Set Space3,
      IsCompact K ∧ ContractibleSpace K ∧ IsClosed E ∧
      euclideanBoundary ∩ E = K ∧
      euclideanBoundary ∪ E = euclideanBoundary ∪ (Metric.ball p s)ᶜ ∧
      (Metric.ball p s)ᶜ ⊆ E ∧ E ⊆ (Metric.ball p r)ᶜ ∧
      ∀ U V : Set Space3, IsOpen U → IsOpen V → euclideanBoundary ⊆ U → E ⊆ V →
        ∃ U' V' : Set Space3, IsOpen U' ∧ IsOpen V' ∧
          euclideanBoundary ⊆ U' ∧ E ⊆ V' ∧ U' ⊆ U ∧ V' ⊆ V ∧
          ∃ h : U' ∩ V' ⊆ U ∩ V,
            IntegerHomology.reducedZeroMap (IntegerHomology.setInclusion h) = 0

end RauzyN4.BoundaryObstacleGoal

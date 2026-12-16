import RauzyN4.FrozenOriginalM1TwoObligationsGoal

noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.UniformBoundaryFillingGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal EndImageFillingGoal
set_option autoImplicit false
set_option Elab.async false

/-- One radius for the ENTIRE compact original boundary and both sides.
This is a precise boundary-centered uniform filling statement, not an
unproved invocation of a differently defined global 1-ULC predicate. -/
def UniformOriginalBoundaryFilling : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon →
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ (inside : Bool) (p : Space3), p ∈ euclideanBoundary →
        ∀ f : C(PathDisk.Sphere,Space3),
          range f ⊆ openSide inside ∩ Metric.ball p delta →
          ∃ F : C(PathDisk.Disk,Space3),
            F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
            range F ⊆ openSide inside ∩ Metric.ball p epsilon

def FrozenUniformBoundaryFillingGoal : Prop :=
  OriginalTwoSidedM1 → UniformOriginalBoundaryFilling

end RauzyN4.UniformBoundaryFillingGoal

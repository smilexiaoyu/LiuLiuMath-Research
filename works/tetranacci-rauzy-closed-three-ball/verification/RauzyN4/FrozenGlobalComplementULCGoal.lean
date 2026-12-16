import RauzyN4.ActualPunctureCapCertified
import RauzyN4.UniformOriginalBoundaryFilling
import Mathlib.Analysis.Convex.Contractible

/-! Frozen targets for the actual original complement, not a finite model.
All large unresolved geometric inputs remain explicit arguments. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.GlobalComplementULCGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
open EndImageFillingGoal UniformBoundaryFillingGoal
set_option autoImplicit false
set_option Elab.async false

/-- Arbitrary centers IN either full open side, uniformly over both sides. -/
def UniformSideBallFilling : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon →
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ (inside : Bool) (x : Space3), x ∈ openSide inside →
        ∀ f : C(PathDisk.Sphere, Space3),
          range f ⊆ openSide inside ∩ Metric.ball x delta →
          ∃ F : C(PathDisk.Disk, Space3),
            F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
            range F ⊆ openSide inside ∩ Metric.ball x epsilon

/-- The metric small-circle extension clause of 1-ULC on the ENTIRE actual
complement. The radius precedes the map and is uniform on the unbounded exterior.
This predicate does not assert a 0-ULC path condition across the two sides. -/
def OriginalComplementOneULC : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon →
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ f : C(PathDisk.Sphere, Space3),
        range f ⊆ euclideanBoundaryᶜ →
        Metric.diam (range f) < delta →
          ∃ F : C(PathDisk.Disk, Space3),
            F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
            range F ⊆ euclideanBoundaryᶜ ∧
            Metric.diam (range F) < epsilon

/-- No compactification or surface-group theorem is baked into the target. -/
def FrozenGlobalComplementULCGoal : Prop :=
  OriginalTwoSidedM1 ↔ OriginalComplementOneULC

end RauzyN4.GlobalComplementULCGoal

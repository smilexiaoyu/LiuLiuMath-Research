import RauzyN4.OriginalKernelGeometryCertified
import RauzyN4.ControlledCircleFilling
import Mathlib.GroupTheory.Solvable

/-! Independent goals for the corrected written-proof route.
These kill IMAGES of the unchanged local kernel, not the kernel itself.
Actual compactifications and surface-end existence remain unproved. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.EndImageFillingGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
set_option autoImplicit false
set_option Elab.async false

/-- Every perfect subgroup, including infinitely generated ones, is trivial. -/
def NoPerfectSubgroups (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, ⁅H, H⁆ = H → H = ⊥

/-- Literal original open-side inclusion at the same ambient point. -/
def sideInclusion (inside : Bool) {V O : Set Space3} (hVO : V ⊆ O) :
    C(↥(openSide inside ∩ V), ↥(openSide inside ∩ O)) :=
  ContinuousMap.inclusion (inter_subset_inter_right (openSide inside) hVO)

/-- Only the image in the LARGER target is required trivial. -/
def KernelImageZero (inside : Bool) {V O : Set Space3} (hVO : V ⊆ O) : Prop :=
  ∀ (a : ↥(openSide inside ∩ V)) (g : localKernel inside V a),
    FundamentalGroup.map (sideInclusion inside hVO) a g.val = 1

/-- Actual based inclusion factorization. This is still a geometric INPUT. -/
def ActualGoodFactorization (inside : Bool) {V O : Set Space3}
    (hVO : V ⊆ O) : Prop :=
  ∀ a : ↥(openSide inside ∩ V),
    ∃ (G : Type) (groupG : Group G), letI := groupG
      NoPerfectSubgroups G ∧
      ∃ (theta : FundamentalGroup ↥(openSide inside ∩ V) a →* G)
        (psi : G →* FundamentalGroup ↥(openSide inside ∩ O)
          (sideInclusion inside hVO a)),
        psi.comp theta = FundamentalGroup.map (sideInclusion inside hVO) a

/-- One radius before every source, map, basepoint, target group and detector. -/
def UniformSmallSourceDetectionGoal : Prop :=
  ∀ (inside : Bool) (V : Set Space3), IsOpen V →
    ∀ p : ↥(closedSide inside ∩ V),
      ∃ delta : ℝ, 0 < delta ∧
        ∀ (X : Type) [TopologicalSpace X]
          (h : C(X, ↥(openSide inside ∩ V))),
          (∀ x, dist (h x : Space3) (p : Space3) < delta) →
          ∀ (x : X) (G : Type) [Group G], NoPerfectSubgroups G →
            ∀ chi : FundamentalGroup ↥(openSide inside ∩ V) (h x) →* G,
              chi.comp (FundamentalGroup.map h x) = 1

/-- Uniform extension with the entire parameterized original boundary.
The only unpaid geometric input is the displayed original kernel-image map. -/
def UniformOpenSideFillingGoal : Prop :=
  ∀ (inside : Bool) (V O : Set Space3), IsOpen V →
    ∀ hVO : V ⊆ O, KernelImageZero inside hVO →
      ∀ p : ↥(closedSide inside ∩ V),
        ∃ delta : ℝ, 0 < delta ∧
          ∀ f : C(PathDisk.Sphere, Space3),
            Set.range f ⊆ openSide inside ∩ Metric.ball (p : Space3) delta →
            ∃ F : C(PathDisk.Disk, Space3),
              F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
              Set.range F ⊆ openSide inside ∩ O

/-- Geometric obligation; not an already constructed factorization. -/
def LocalGoodFactorizations : Prop :=
  ∀ (inside : Bool) (p : Space3), p ∈ euclideanBoundary →
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ (V : Set Space3), IsOpen V ∧ p ∈ V ∧
        ∃ hVO : V ⊆ Metric.ball p epsilon, ActualGoodFactorization inside hVO

def OriginalTwoSidedM1 : Prop :=
  ∀ (inside : Bool) (p : Space3), p ∈ euclideanBoundary →
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
        ∀ f : C(PathDisk.Sphere, Space3),
          Set.range f ⊆ openSide inside ∩ Metric.ball p delta →
          ∃ F : C(PathDisk.Disk, Space3),
            F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
            Set.range F ⊆ openSide inside ∩ Metric.ball p epsilon

end RauzyN4.EndImageFillingGoal

import RauzyN4.StandardSurfaceModels

/-! Literal original-object detector target. Genus is quantified AFTER the
single source radius. A separate geometric presentation statement remains
explicitly UNPROVED and is never a disguised new axiom. -/
noncomputable section
open Set Topology
open scoped ContinuousMap Manifold
namespace RauzyN4.OriginalSurfaceModelGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal EndImageFillingGoal
open StandardSurfaceModels CompletionBoundarySurfaceGoal
set_option autoImplicit false
set_option Elab.async false

def FrozenOriginalAllSurfaceDetectorsGoal : Prop :=
  ∀ (p : Space3), p ∈ euclideanBoundary → ∀ epsilon : ℝ, 0 < epsilon →
    ∃ delta : ℝ, 0 < delta ∧ ∃ hde : delta ≤ epsilon,
      ∀ (inside : Bool) (a : ↥(openSide inside ∩ Metric.ball p delta)) (k : Kind)
        (chi : FundamentalGroup ↥(openSide inside ∩ Metric.ball p epsilon)
          (sideInclusion inside (Metric.ball_subset_ball hde) a) →* GroupOf k),
        chi.comp (FundamentalGroup.map
          (sideInclusion inside (Metric.ball_subset_ball hde)) a) = 1

/-- Ordinary geometric-to-presentation obligation. NOT proved here. -/
def ClosedSurfacePresentationPrinciple : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane2 S] [IsManifold (𝓡 2) 0 S]
    [CompactSpace S] [SecondCountableTopology S] [PathConnectedSpace S],
    ∀ s : S, ∃ k : Kind, Nonempty (FundamentalGroup S s ≃* GroupOf k)

def FrozenPresentationToOriginalM1Goal : Prop :=
  CapTreeCompletion.TerminalCompletion → ClosedSurfacePresentationPrinciple →
    UniformBoundaryFillingGoal.UniformOriginalBoundaryFilling

end RauzyN4.OriginalSurfaceModelGoal

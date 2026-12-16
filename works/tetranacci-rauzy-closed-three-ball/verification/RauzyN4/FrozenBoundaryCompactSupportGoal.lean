import RauzyN4.OriginalBoundaryPuncturedCoordinates

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.BoundaryCompactSupportGoal
open R148ActualEuclideanBoundarySphere OriginalBoundaryPuncturedCoordinates
set_option autoImplicit false
set_option Elab.async false

def window (p : euclideanBoundary) (r : ℝ) : Set euclideanBoundary :=
  {x | (x : Space3) ∈ Metric.ball (p : Space3) r}

theorem window_open (p : euclideanBoundary) (r : ℝ) : IsOpen (window p r) :=
  Metric.isOpen_ball.preimage continuous_subtype_val

def extension {P Q : Set euclideanBoundary} (hP : IsOpen P) (hPQ : P ⊆ Q) :
    integralCompactlySupportedCohomology 1 P →ₗ[ℤ] integralCompactlySupportedCohomology 1 Q :=
  integralCompactlySupportedCohomologyPushforward 1 (ContinuousMap.inclusion hPQ)
    (IsOpenEmbedding.inclusion hPQ (hP.preimage continuous_subtype_val))

/-- Exact intrinsic compact-support input, NOT homology of an ambient side.
A genuine open disk and a single source radius are outputs. -/
def OriginalBoundaryCompactSupportGoal : Prop :=
  ∀ p : euclideanBoundary, ∀ s : ℝ, 0 < s →
    ∃ r : ℝ, 0 < r ∧ ∃ hrs : r ≤ s,
    ∃ D : Set euclideanBoundary, IsOpen D ∧
      window p r ⊆ D ∧ D ⊆ window p s ∧ Nonempty (Plane2 ≃ₜ D) ∧
      Subsingleton (integralCompactlySupportedCohomology 1 D) ∧
      extension (window_open p r)
        (show window p r ⊆ window p s from fun _ hx => Metric.ball_subset_ball hrs hx) = 0

end RauzyN4.BoundaryCompactSupportGoal

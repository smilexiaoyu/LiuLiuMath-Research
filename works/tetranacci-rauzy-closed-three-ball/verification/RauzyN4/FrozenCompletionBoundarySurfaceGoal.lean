import RauzyN4.OriginalEndImageCertified
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Connected.LocallyConnected

/-! Independent target. The source is the literal complement of the original
open image in the supplied compactification. Surface charts and component
finiteness are outputs, never extra assumptions. No completion is produced. -/
noncomputable section
open Set Topology
open scoped Manifold
namespace RauzyN4.CompletionBoundarySurfaceGoal
open CompletionGluing CompletionBoundaryCharts
set_option autoImplicit false
set_option Elab.async false

abbrev Plane2 := EuclideanSpace ℝ (Fin 2)
abbrev ActualBoundary {X : Type} [TopologicalSpace X] (c : Completion X) := ↥(c.coreᶜ)

def FrozenActualBoundarySurfaceGoal : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (c : Completion X),
    BoundaryCharts halfInterior c →
    ∃ charts : ChartedSpace Plane2 (ActualBoundary c), letI := charts
      IsManifold (𝓡 2) 0 (ActualBoundary c) ∧
      CompactSpace (ActualBoundary c) ∧
      SecondCountableTopology (ActualBoundary c) ∧
      LocallyPathConnectedSpace (ActualBoundary c) ∧
      Finite (ConnectedComponents (ActualBoundary c))

end RauzyN4.CompletionBoundarySurfaceGoal

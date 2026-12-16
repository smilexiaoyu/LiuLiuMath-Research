import RauzyN4.ActualCompletionBoundaryAtlas

/-! The entire literal added boundary is a compact boundaryless topological
2-manifold. Component finiteness follows from the produced atlas, not from
a supplied finite index set or a claimed surface name. -/
noncomputable section
open Set Topology
open scoped Manifold
namespace RauzyN4.ActualCompletionBoundarySurface
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open ActualCompletionBoundaryAtlas
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {X : Type} [TopologicalSpace X] (c : Completion X)

theorem boundary_compact : CompactSpace (ActualBoundary c) :=
  isCompact_iff_compactSpace.mp c.open_embedding.isOpen_range.isClosed_compl.isCompact

theorem boundary_isManifold (bc : BoundaryCharts halfInterior c) :
    letI := boundaryAtlas c bc
    IsManifold (𝓡 2) 0 (ActualBoundary c) := by
  letI := boundaryAtlas c bc
  infer_instance

theorem boundary_secondCountable (bc : BoundaryCharts halfInterior c) :
    SecondCountableTopology (ActualBoundary c) := by
  letI := boundaryAtlas c bc
  letI := boundary_compact c
  exact ChartedSpace.secondCountable_of_sigmaCompact Plane2 (ActualBoundary c)

theorem boundary_locallyPathConnected (bc : BoundaryCharts halfInterior c) :
    LocallyPathConnectedSpace (ActualBoundary c) := by
  letI := boundaryAtlas c bc
  exact ChartedSpace.locallyPathConnectedSpace Plane2 (ActualBoundary c)

theorem boundary_components_finite (bc : BoundaryCharts halfInterior c) :
    Finite (ConnectedComponents (ActualBoundary c)) := by
  letI := boundary_compact c
  letI := boundary_locallyPathConnected c bc
  infer_instance

theorem original_frozen_goal : FrozenActualBoundarySurfaceGoal := by
  intro X _ c bc
  refine ⟨boundaryAtlas c bc, boundary_isManifold c bc, boundary_compact c,
    boundary_secondCountable c bc,boundary_locallyPathConnected c bc,
    boundary_components_finite c bc⟩

end RauzyN4.ActualCompletionBoundarySurface

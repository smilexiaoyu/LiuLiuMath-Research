import RauzyN4.GlobalComplementULC
import DifferentialGeometry.External.ClassificationOfSurfaces.Moise.GeometricTriangulation

/-! Frozen geometric target. The source is the actual C0 surface; the target
is a literal finite union of standard barycentric triangles, not a new label
for the original space. No triangulation or presentation is a caller input. -/
noncomputable section
open Set Topology
open scoped Manifold ContinuousMap
namespace RauzyN4.ActualSurfaceGeometryGoal
open CompletionBoundarySurfaceGoal CompletionGluing CompletionBoundaryCharts
open CompletionBoundaryDecompositionGoal ActualCompletionBoundaryComponents
open LeanEval.Topology.ClassificationOfSurfaces
set_option autoImplicit false
set_option Elab.async false

/-- Every actual compact connected plane-charted surface receives real triangles. -/
def FrozenActualC0Triangulation : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane2 S] [CompactSpace S] [ConnectedSpace S],
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (faces : Finset (Finset V)),
      (∀ t ∈ faces, t.card = 3) ∧
      Nonempty (GeometricRealization V faces ≃ₜ S)

/-- The literal boundary components of a GIVEN completion, with no replacement
surface or triangulation hypothesis. This does not assert completion existence. -/
def FrozenActualCompletionComponentTriangulation : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (c : Completion X),
    BoundaryCharts halfInterior c → ∀ i : ComponentIndex c,
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (faces : Finset (Finset V)),
        (∀ t ∈ faces, t.card = 3) ∧
        Nonempty (GeometricRealization V faces ≃ₜ ↥(componentSet c i))

end RauzyN4.ActualSurfaceGeometryGoal

import N4SurfacePort.ClassificationOfSurfaces.Representatives
import Mathlib.Geometry.Manifold.Instances.Real

/-! Frozen targets use the exact benchmark-owned quotient spaces. They require
no supplied triangulation, finite polygon, homeomorphism, or pi1 presentation. -/
noncomputable section
open Set Topology
open scoped Manifold
namespace RauzyN4.ActualSurfaceNormalFormGoal
open LeanEval.Topology.ClassificationOfSurfaces
set_option autoImplicit false
set_option Elab.async false

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def FrozenActualC0NormalForm : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace Plane S] [CompactSpace S] [ConnectedSpace S],
      Nonempty (S ≃ₜ SphereRepresentative) ∨
      ∃ p n : ℕ,
        ((1 ≤ p ∨ 1 ≤ n) ∧ Nonempty (S ≃ₜ Quot (OrientableRel p n))) ∨
        (1 ≤ p ∧ Nonempty (S ≃ₜ Quot (NonOrientableRel p n)))

/-- Indexing is purely finite natural-number data. These are TOPOLOGICAL
quotients of the actual closed complex disk, not prelabelled good groups. -/
def ModelSpace : NormalForm → Type
  | .sphere => SphereRepresentative
  | .orientable p n => Quot (OrientableRel p n)
  | .nonOrientable p n => Quot (NonOrientableRel p n)

instance modelSpaceTopology (N : NormalForm) : TopologicalSpace (ModelSpace N) := by
  cases N <;> dsimp only [ModelSpace] <;> infer_instance

structure Model (S : Type*) [TopologicalSpace S] where
  kind : NormalForm
  admissible : kind.IsEvalAdmissible
  homeomorph : S ≃ₜ ModelSpace kind

end RauzyN4.ActualSurfaceNormalFormGoal

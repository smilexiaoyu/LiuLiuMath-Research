import RauzyN4.ExpandedUnionTable
import RauzyN4.OriginalRootUniformCircleLC1

/-!
Final specialization of the original-root LC1 theorems.

The three statements below have NO free `Expanded`-atlas hypothesis.  Each
proof supplies the concrete family built from all 1220 original expanded
coface certificates.  The roots, metric, paths, sphere and disk are the
unchanged objects imported from the existing original Rauzy development.

This file does not assert that a root is a disk or that the tile is a ball.
-/
noncomputable section
open Set Filter Topology
namespace RauzyN4

/-- One positive radius works for all twelve original roots, every center,
    every basepoint, and every continuous based loop.  The entire contraction
    stays in the prescribed original-root neighborhood, with basepoint fixed. -/
theorem original_roots_uniform_LC1 :
    ∀ ε > 0, ∃ δ > 0, δ ≤ ε ∧
      ∀ r : Fin 12, ∀ x a : rootContact r, ∀ p : Path a a,
        (∀ t : unitInterval, dist (p t) x < δ) →
        ∃ H : p.Homotopy (Path.refl a),
          ∀ z : AllLoopFill.Square, dist (H z) x < ε :=
  Coloured.Common.OriginalLC1.twelve_root_uniform_loop_control
    Coloured.Common.UnionGraphs.Finite.expanded

/-- Every continuous map of the ACTUAL unit circle extends to the ACTUAL
    closed unit disk.  The restriction equals the original circle map at
    every parameter, and every point of the filling remains in the root. -/
theorem original_roots_uniform_circle_extensions :
    ∀ ε > 0, ∃ δ > 0, δ ≤ ε ∧
      ∀ r : Fin 12, ∀ x : rootContact r,
        ∀ f : C(PathDisk.Sphere, rootContact r),
          (∀ z : PathDisk.Sphere, dist (f z) x < δ) →
          ∃ F : C(PathDisk.Disk, rootContact r),
            F.comp (ContinuousMap.inclusion
              Metric.sphere_subset_closedBall) = f ∧
            ∀ z : PathDisk.Disk, dist (F z) x < ε :=
  Coloured.Common.OriginalLC1.twelve_root_uniform_circle_extensions
    Coloured.Common.UnionGraphs.Finite.expanded

/-- Ambient-original-value form: all points of the homotopy, not only its
    boundary, belong to the same complete original root and its ε-ball. -/
theorem original_roots_original_value_LC1 :
    ∀ ε > 0, ∃ δ > 0, δ ≤ ε ∧
      ∀ r : Fin 12, ∀ x ∈ rootContact r,
        ∀ a : R4, ∀ p : Path a a,
          (∀ t : unitInterval,
            p t ∈ rootContact r ∧ dist (p t) x < δ) →
          ∃ H : p.Homotopy (Path.refl a),
            ∀ z : AllLoopFill.Square,
              H z ∈ rootContact r ∧ dist (H z) x < ε :=
  Coloured.Common.OriginalLC1.twelve_root_original_value_LC1
    Coloured.Common.UnionGraphs.Finite.expanded

end RauzyN4

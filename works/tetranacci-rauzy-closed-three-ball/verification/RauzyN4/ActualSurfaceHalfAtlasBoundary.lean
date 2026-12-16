import RauzyN4.ActualSurfaceHalfAtlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-! The half-space atlas on the original boundaryless surface has EMPTY
manifold boundary. Recharting does not introduce an artificial boundary. -/
noncomputable section
open Set Topology
open scoped Manifold
namespace RauzyN4.ActualSurfaceHalfAtlasBoundary
open ActualSurfaceHalfAtlas
set_option autoImplicit false
set_option Elab.async false

variable (S : Type*) [TopologicalSpace S] [ChartedSpace Plane S]

theorem every_original_point_interior (p : S) :
    letI := halfAtlas S
    (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p := by
  letI := halfAtlas S
  unfold ModelWithCorners.IsInteriorPoint
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  change 0 < (chartAt Half p p).val 0
  rw [original_center_first_coordinate S p]
  exact zero_lt_one

theorem original_manifold_boundary_empty :
    letI := halfAtlas S
    (modelWithCornersEuclideanHalfSpace 2).boundary S = ∅ := by
  letI := halfAtlas S
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h := every_original_point_interior S p
  exact ((modelWithCornersEuclideanHalfSpace 2).isInteriorPoint_iff_not_isBoundaryPoint p).mp h hp

end RauzyN4.ActualSurfaceHalfAtlasBoundary

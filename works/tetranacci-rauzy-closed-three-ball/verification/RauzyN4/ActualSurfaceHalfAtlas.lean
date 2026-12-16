import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Produce a half-space atlas on the SAME actual boundaryless plane-charted
space. Every chart center lands strictly in the interior. No triangulation,
normal form, compactification, or replacement surface is assumed. -/
noncomputable section
open Set Topology WithLp
open scoped Manifold
namespace RauzyN4.ActualSurfaceHalfAtlas
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Half := EuclideanHalfSpace 2

def oneVector : Plane := toLp 2 (fun _ => 1)

/-- The literal inclusion of the positive half-plane, reversed as a chart. -/
def positiveHalfChart : OpenPartialHomeomorph Plane Half where
  toFun := (modelWithCornersEuclideanHalfSpace 2).symm
  invFun := Subtype.val
  source := {v | 0 < v 0}
  target := {v | 0 < v.val 0}
  map_source' := by
    intro v hv
    change 0 < ((modelWithCornersEuclideanHalfSpace 2).symm v).val 0
    simpa [modelWithCornersEuclideanHalfSpace_symm_apply] using
      (lt_of_lt_of_le hv (le_max_left (v 0) 0))
  map_target' := fun _ hv => hv
  left_inv' := by
    intro v hv
    exact (modelWithCornersEuclideanHalfSpace 2).right_inv ⟨⟨v,le_of_lt hv⟩,rfl⟩
  right_inv' := by
    intro v _
    exact (modelWithCornersEuclideanHalfSpace 2).left_inv v
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := (modelWithCornersEuclideanHalfSpace 2).continuous_invFun.continuousOn
  continuousOn_invFun := continuous_subtype_val.continuousOn

def centeredHalfChart (x : Plane) : OpenPartialHomeomorph Plane Half :=
  (Homeomorph.addLeft (oneVector - x)).toOpenPartialHomeomorph.trans positiveHalfChart

theorem center_mem_source (x : Plane) : x ∈ (centeredHalfChart x).source := by
  refine ⟨mem_univ x,?_⟩
  change 0 < ((oneVector - x) + x) 0
  simp [oneVector]

theorem center_first_coordinate (x : Plane) :
    ((centeredHalfChart x) x).val 0 = 1 := by
  change ((modelWithCornersEuclideanHalfSpace 2).symm ((oneVector - x) + x)).val 0 = 1
  simp [oneVector, modelWithCornersEuclideanHalfSpace_symm_apply]

@[reducible] def planeHalfAtlas : ChartedSpace Half Plane where
  atlas := range centeredHalfChart
  chartAt := centeredHalfChart
  mem_chart_source := center_mem_source
  chart_mem_atlas := fun x => mem_range_self x

variable (S : Type*) [TopologicalSpace S] [ChartedSpace Plane S]

/-- Only the charts change. The underlying type and topology are untouched. -/
@[reducible] def halfAtlas : ChartedSpace Half S := by
  letI := planeHalfAtlas
  exact ChartedSpace.comp Half Plane S

theorem original_center_first_coordinate (p : S) :
    letI := halfAtlas S
    (chartAt Half p p).val 0 = 1 := by
  exact center_first_coordinate (chartAt Plane p p)

theorem produced_C0_manifold :
    letI := halfAtlas S
    IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 S := by
  letI := halfAtlas S
  infer_instance

end RauzyN4.ActualSurfaceHalfAtlas

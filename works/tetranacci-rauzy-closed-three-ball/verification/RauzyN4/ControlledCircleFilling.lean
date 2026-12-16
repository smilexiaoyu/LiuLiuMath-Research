import RauzyN4.PathDiskExtension

/-! Exact conversion of a controlled based square contraction to a map of
the closed unit disk extending ANY original circle map. The whole disk keeps
the same open-ball bound; no triangulation or piecewise path assumption occurs. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.ControlledCircle
open DifferentialGeometry.Topology
set_option maxHeartbeats 4000000

variable {X : Type*} [TopologicalSpace X]

def spherePath (f : C(PathDisk.Sphere,X)) :
    Path (f (PathDisk.boundaryPoint 0)) (f (PathDisk.boundaryPoint 0)) :=
  circleToPath (⟨f.comp (PathDisk.circleParameter.symm : C(loopCircle,PathDisk.Sphere)),rfl⟩ :
    basedCircleLoop (f (PathDisk.boundaryPoint 0)))

@[simp] theorem spherePath_value (f : C(PathDisk.Sphere,X)) (t : unitInterval) :
    spherePath f t=f (PathDisk.boundaryPoint t) := rfl

theorem boundaryPoint_surjective : Function.Surjective PathDisk.boundaryPoint := by
  intro z
  obtain ⟨t,ht⟩ := unitInterval_to_loopCircle_surjective (PathDisk.circleParameter z)
  refine ⟨t,?_⟩
  change PathDisk.circleParameter.symm (t.val : loopCircle)=z
  have ht' : (t.val : loopCircle)=PathDisk.circleParameter z := ht
  rw [ht',PathDisk.circleParameter.symm_apply_apply]

theorem boundary_of_spherePath (f : C(PathDisk.Sphere,X)) : PathDisk.boundaryLoop (spherePath f)=f := by
  ext z
  obtain ⟨t,rfl⟩ := boundaryPoint_surjective z
  rw [PathDisk.boundaryLoop_parameter,spherePath_value]

variable [PseudoMetricSpace X]

theorem disk_of_controlled_contraction (f : C(PathDisk.Sphere,X)) (x : X) (ε : ℝ)
    (H : (spherePath f).Homotopy (Path.refl (f (PathDisk.boundaryPoint 0))))
    (hH : ∀ z : unitInterval × unitInterval,dist (H z) x<ε) :
    ∃ F : C(PathDisk.Disk,X),F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall)=f ∧
      ∀ z : PathDisk.Disk,dist (F z) x<ε := by
  let A : Set X := Metric.ball x ε
  have hp (t : unitInterval) : spherePath f t ∈ A := by
    have hh := hH (0,t)
    rwa [H.apply_zero] at hh
  have ha : f (PathDisk.boundaryPoint 0) ∈ A := by simpa only [Path.source] using hp 0
  let q : Path (⟨f (PathDisk.boundaryPoint 0),ha⟩ : A) ⟨f (PathDisk.boundaryPoint 0),ha⟩ := {
    toFun t := ⟨spherePath f t,hp t⟩
    continuous_toFun := (spherePath f).continuous.subtype_mk _
    source' := Subtype.ext (spherePath f).source
    target' := Subtype.ext (spherePath f).target }
  let J : q.Homotopy (Path.refl (⟨f (PathDisk.boundaryPoint 0),ha⟩ : A)) := {
    toFun z := ⟨H z,hH z⟩
    continuous_toFun := H.continuous.subtype_mk _
    map_zero_left t := Subtype.ext (H.apply_zero t)
    map_one_left t := Subtype.ext (H.apply_one t)
    prop' t y hy := Subtype.ext (H.prop' t y hy) }
  let F := PathDisk.filling (show q.Homotopic (Path.refl _) from ⟨J⟩)
  refine ⟨(⟨Subtype.val,continuous_subtype_val⟩ : C(A,X)).comp F,?_,fun z => (F z).property⟩
  ext z
  obtain ⟨t,rfl⟩ := boundaryPoint_surjective z
  change (F (ContinuousMap.inclusion Metric.sphere_subset_closedBall (PathDisk.boundaryPoint t))).val=_
  rw [PathDisk.filling_parameter]
  exact spherePath_value f t

end RauzyN4.ControlledCircle

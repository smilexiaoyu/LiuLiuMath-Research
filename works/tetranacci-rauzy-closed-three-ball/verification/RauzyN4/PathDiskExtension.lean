import Mathlib
import DifferentialGeometry.Topology.LoopSpace.Rotation
import DifferentialGeometry.Topology.Homotopy.SphereFilling

/-! A based-path contraction gives a continuous map from the actual closed
Euclidean disk. The full circle parameter, including its glued endpoint,
is preserved. This does not assert that the resulting map is injective. -/
noncomputable section
open Set
namespace RauzyN4.PathDisk
open DifferentialGeometry.Topology
set_option maxHeartbeats 3000000

abbrev Sphere := Metric.sphere (0 : ℂ) 1
abbrev Disk := Metric.closedBall (0 : ℂ) 1

def sphereCircle : Sphere ≃ₜ Circle := Homeomorph.setCongr (by ext z; simp)
def circleParameter : Sphere ≃ₜ loopCircle :=
  sphereCircle.trans (AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm

def boundaryPoint (t : unitInterval) : Sphere := circleParameter.symm (t.val : loopCircle)

variable {X : Type*} [TopologicalSpace X] {x : X}

def boundaryLoop (p : Path x x) : C(Sphere,X) :=
  (pathToCircle p).comp (circleParameter : C(Sphere,loopCircle))

theorem boundaryLoop_parameter (p : Path x x) (t : unitInterval) :
    boundaryLoop p (boundaryPoint t)=p t := by
  change pathToCircle p (circleParameter (circleParameter.symm (t.val : loopCircle)))=p t
  rw [circleParameter.apply_symm_apply]
  exact pathToCircle_coe p t

theorem circle_refl (x : X) : pathToCircle (Path.refl x)=ContinuousMap.const loopCircle x := by
  ext θ
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective θ
  exact pathToCircle_coe (Path.refl x) t

theorem boundaryLoop_null {p : Path x x} (h : p.Homotopic (Path.refl x)) : (boundaryLoop p).Nullhomotopic := by
  have hh := pathToCircle_homotopic h
  rw [circle_refl] at hh
  have hn : (pathToCircle p).Nullhomotopic := ⟨x,hh⟩
  exact hn.comp_left (circleParameter : C(Sphere,loopCircle))

/-- Full equality on the actual unit sphere, not only a finite set of nodes. -/
theorem exists_disk {p : Path x x} (h : p.Homotopic (Path.refl x)) :
    ∃ u : C(Disk,X),u.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall)=boundaryLoop p :=
  exists_continuous_closedBall_of_nullhomotopic (boundaryLoop_null h)

def filling {p : Path x x} (h : p.Homotopic (Path.refl x)) : C(Disk,X) := (exists_disk h).choose

theorem filling_boundary {p : Path x x} (h : p.Homotopic (Path.refl x)) :
    (filling h).comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall)=boundaryLoop p :=
  (exists_disk h).choose_spec

theorem filling_parameter {p : Path x x} (h : p.Homotopic (Path.refl x)) (t : unitInterval) :
    filling h (ContinuousMap.inclusion Metric.sphere_subset_closedBall (boundaryPoint t))=p t := by
  have hh := congrArg (fun f : C(Sphere,X) => f (boundaryPoint t)) (filling_boundary h)
  exact hh.trans (boundaryLoop_parameter p t)

end RauzyN4.PathDisk

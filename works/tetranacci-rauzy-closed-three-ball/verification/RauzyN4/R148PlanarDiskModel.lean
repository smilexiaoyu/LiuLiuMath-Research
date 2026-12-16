import RauzyN4.R148FiniteMirroredCellCovers
import DifferentialGeometry.Topology.PlanarJordan.Transport
import DifferentialGeometry.External.Schoenflies.BoundaryContinuity2
import Mathlib.Analysis.Convex.GaugeRescale

/-!
An actual closed Euclidean unit-disk model for every genuine planar
Jordan cell.  The ambient map first comes from the planar relative
Schoenflies theorem and then from the existing convex gauge-rescaling
homeomorphism of the entire plane.  Whole closed domain, whole boundary,
and whole inside are all identified.

The separate parameter homeomorphism matches complete embedded circle
ranges through their common loopCircle parameter.  In particular it
constructs the initial actual-Cell/reference-Cell boundary map without
any supplied boundary correspondence.  It does not identify the actual
abstract Cell closed domain with the plane.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology

namespace RauzyN4.R148PlanarDiskModel
open R148FiniteJordanProtection R148FiniteMirroredCellCovers
open DifferentialGeometry.Topology.PlanarJordan

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

abbrev Plane := Schoenflies.Plane

/-! A canonical parameter correspondence for WHOLE embedded circles. -/

section CircleParameters
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def circleParameterHomeomorph (j : C(loopCircle,X)) (k : C(loopCircle,Y))
    (hj : IsClosedEmbedding j) (hk : IsClosedEmbedding k) :
    ↥(range j) ≃ₜ ↥(range k) :=
  hj.isEmbedding.toHomeomorph.symm.trans hk.isEmbedding.toHomeomorph

theorem circleParameterHomeomorph_apply (j : C(loopCircle,X)) (k : C(loopCircle,Y))
    (hj : IsClosedEmbedding j) (hk : IsClosedEmbedding k) (t : loopCircle) :
    (circleParameterHomeomorph j k hj hk ⟨j t,mem_range_self t⟩ : Y) = k t := by
  change (hk.isEmbedding.toHomeomorph
    (hj.isEmbedding.toHomeomorph.symm ⟨j t,mem_range_self t⟩) : Y) = k t
  rw [hj.isEmbedding.toHomeomorph_symm_apply]
  rfl

theorem circleParameterHomeomorph_symm_apply (j : C(loopCircle,X)) (k : C(loopCircle,Y))
    (hj : IsClosedEmbedding j) (hk : IsClosedEmbedding k) (t : loopCircle) :
    ((circleParameterHomeomorph j k hj hk).symm ⟨k t,mem_range_self t⟩ : X) = j t := by
  change (hj.isEmbedding.toHomeomorph
    (hk.isEmbedding.toHomeomorph.symm ⟨k t,mem_range_self t⟩) : X) = j t
  rw [hk.isEmbedding.toHomeomorph_symm_apply]
  rfl

end CircleParameters

/-- Only the common circle parameter is used.  There is no supplied e. -/
def boundaryParameterHomeomorph (P : Cell) (Q : PlanarCell) :
    ↥(range P.circle) ≃ₜ ↥Q.boundary :=
  circleParameterHomeomorph P.circle Q.circle P.embedded Q.embedded

theorem boundaryParameterHomeomorph_apply (P : Cell) (Q : PlanarCell) (t : loopCircle) :
    boundaryParameterHomeomorph P Q ⟨P.circle t,mem_range_self t⟩ =
      ⟨Q.circle t,mem_range_self t⟩ := by
  apply Subtype.ext
  exact circleParameterHomeomorph_apply P.circle Q.circle P.embedded Q.embedded t

theorem boundaryParameterHomeomorph_symm_apply (P : Cell) (Q : PlanarCell) (t : loopCircle) :
    (boundaryParameterHomeomorph P Q).symm ⟨Q.circle t,mem_range_self t⟩ =
      ⟨P.circle t,mem_range_self t⟩ := by
  apply Subtype.ext
  exact circleParameterHomeomorph_symm_apply P.circle Q.circle P.embedded Q.embedded t

/-! The existing convex radial homeomorphism supplies the true disk. -/

theorem exists_square_disk_ambient :
    ∃ R : Plane ≃ₜ Plane,
      R '' Schoenflies.Plane.closedSquare 0 1 = Metric.closedBall (0 : Plane) 1 ∧
      R '' Schoenflies.modelCurve = Metric.sphere (0 : Plane) 1 ∧
      R '' Schoenflies.Plane.openSquare 0 1 = Metric.ball (0 : Plane) 1 := by
  obtain ⟨R,hi,hc,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (Schoenflies.Plane.convex_closedSquare 0 1)
    (by
      rw [Schoenflies.interior_closedSquare_zero_one]
      exact ⟨0,Schoenflies.Plane.mem_openSquare_self zero_lt_one⟩)
    (Schoenflies.Plane.isBounded_closedSquare 0 1)
  rw [(Schoenflies.Plane.isClosed_closedSquare 0 1).closure_eq] at hc
  rw [Schoenflies.interior_closedSquare_zero_one] at hi
  rw [← Schoenflies.modelCurve_eq_frontier] at hf
  exact ⟨R,hc,hf,hi⟩

/-- An ambient disk model retains complete image equalities. -/
structure PlanarDiskModel (Q : PlanarCell) where
  ambient : Plane ≃ₜ Plane
  closed_image : ambient '' Q.closed = Metric.closedBall (0 : Plane) 1
  boundary_image : ambient '' Q.boundary = Metric.sphere (0 : Plane) 1
  inside_image : ambient '' Q.inside = Metric.ball (0 : Plane) 1

/-- Every genuine planar cell has an actual ambient disk model.  Neither
a whole closed-domain map nor a disk chart is an input. -/
theorem exists_planar_disk_model (Q : PlanarCell) : Nonempty (PlanarDiskModel Q) := by
  obtain ⟨e⟩ := Q.jordan.homeomorph_modelCurve
  obtain ⟨G,hG⟩ := Schoenflies.jordan_schoenflies_of_homeomorph
    Q.jordan Schoenflies.isJordanCurve_modelCurve e
  have hGb : G '' Q.boundary = Schoenflies.modelCurve := by
    apply Subset.antisymm
    · rintro y ⟨x,hx,rfl⟩
      have hh := hG ⟨x,hx⟩
      rw [hh]
      exact (e ⟨x,hx⟩).property
    · intro y hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
      refine ⟨x,x.property,?_⟩
      exact (hG x).trans (congrArg Subtype.val hx)
  have hGi : G '' Q.inside = Schoenflies.Plane.openSquare 0 1 := by
    change G '' Schoenflies.inside Q.boundary = _
    rw [image_inside,hGb,Schoenflies.inside_modelCurve]
  have hsquare : Schoenflies.Plane.openSquare 0 1 ∪ Schoenflies.modelCurve =
      Schoenflies.Plane.closedSquare 0 1 := by
    ext x
    rw [mem_union,Schoenflies.mem_openSquare_zero_one,Schoenflies.mem_closedSquare_zero_one]
    change (Schoenflies.Plane.supNorm x < 1 ∨ Schoenflies.Plane.supNorm x = 1) ↔
      Schoenflies.Plane.supNorm x ≤ 1
    constructor
    · rintro (h | h)
      · exact h.le
      · exact h.le
    · intro h
      exact lt_or_eq_of_le h
  have hGc : G '' Q.closed = Schoenflies.Plane.closedSquare 0 1 := by
    rw [Q.closed_eq_inside_union_boundary,image_union,hGi,hGb]
    exact hsquare
  obtain ⟨R,hRc,hRb,hRi⟩ := exists_square_disk_ambient
  refine ⟨{ ambient := G.trans R, closed_image := ?_, boundary_image := ?_, inside_image := ?_ }⟩
  · change (fun x => R (G x)) '' Q.closed = _
    rw [← image_image,hGc,hRc]
  · change (fun x => R (G x)) '' Q.boundary = _
    rw [← image_image,hGb,hRb]
  · change (fun x => R (G x)) '' Q.inside = _
    rw [← image_image,hGi,hRi]

namespace PlanarDiskModel
variable {Q : PlanarCell}

def closedHomeomorph (D : PlanarDiskModel Q) :
    ↥Q.closed ≃ₜ ↥(Metric.closedBall (0 : Plane) 1) :=
  (D.ambient.image Q.closed).trans (Homeomorph.setCongr D.closed_image)

def boundaryHomeomorph (D : PlanarDiskModel Q) :
    ↥Q.boundary ≃ₜ ↥(Metric.sphere (0 : Plane) 1) :=
  (D.ambient.image Q.boundary).trans (Homeomorph.setCongr D.boundary_image)

def insideHomeomorph (D : PlanarDiskModel Q) :
    ↥Q.inside ≃ₜ ↥(Metric.ball (0 : Plane) 1) :=
  (D.ambient.image Q.inside).trans (Homeomorph.setCongr D.inside_image)

theorem closedHomeomorph_apply (D : PlanarDiskModel Q) (x : ↥Q.closed) :
    (D.closedHomeomorph x : Plane) = D.ambient x := rfl

theorem boundaryHomeomorph_apply (D : PlanarDiskModel Q) (x : ↥Q.boundary) :
    (D.boundaryHomeomorph x : Plane) = D.ambient x := rfl

theorem insideHomeomorph_apply (D : PlanarDiskModel Q) (x : ↥Q.inside) :
    (D.insideHomeomorph x : Plane) = D.ambient x := rfl

theorem closedHomeomorph_mem_sphere_iff (D : PlanarDiskModel Q) (x : ↥Q.closed) :
    (D.closedHomeomorph x : Plane) ∈ Metric.sphere (0 : Plane) 1 ↔ (x : Plane) ∈ Q.boundary := by
  rw [closedHomeomorph_apply,← D.boundary_image]
  constructor
  · rintro ⟨y,hy,he⟩
    exact D.ambient.injective he ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem closedHomeomorph_mem_ball_iff (D : PlanarDiskModel Q) (x : ↥Q.closed) :
    (D.closedHomeomorph x : Plane) ∈ Metric.ball (0 : Plane) 1 ↔ (x : Plane) ∈ Q.inside := by
  rw [closedHomeomorph_apply,← D.inside_image]
  constructor
  · rintro ⟨y,hy,he⟩
    exact D.ambient.injective he ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

end PlanarDiskModel

/-- A chosen genuine planar disk model, constructed without caller data. -/
def planarDiskModel (Q : PlanarCell) : PlanarDiskModel Q :=
  Classical.choice (exists_planar_disk_model Q)

def closedDiskHomeomorph (Q : PlanarCell) :
    ↥Q.closed ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (planarDiskModel Q).closedHomeomorph

theorem closedDiskHomeomorph_mem_sphere_iff (Q : PlanarCell) (x : ↥Q.closed) :
    (closedDiskHomeomorph Q x : Plane) ∈ Metric.sphere (0 : Plane) 1 ↔
      (x : Plane) ∈ Q.boundary :=
  (planarDiskModel Q).closedHomeomorph_mem_sphere_iff x

theorem closedDiskHomeomorph_mem_ball_iff (Q : PlanarCell) (x : ↥Q.closed) :
    (closedDiskHomeomorph Q x : Plane) ∈ Metric.ball (0 : Plane) 1 ↔
      (x : Plane) ∈ Q.inside :=
  (planarDiskModel Q).closedHomeomorph_mem_ball_iff x

end RauzyN4.R148PlanarDiskModel

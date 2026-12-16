import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
import RauzyN4.OriginalBoundaryPunctureExhaustion

/-! A concrete balanced reference zonotope for the comparison in R148 §9.
Its four generators are e₀, e₁, e₂ and -(e₀+e₁+e₂). This module proves the
whole reference frontier is homeomorphic to the Euclidean unit sphere.

This is a chosen reference model. No equality with the zonotope in R148's
original projected coordinates, no twelve-face/seam identification, and no
identification with the actual Rauzy boundary is asserted here. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148Reference
set_option autoImplicit false
set_option maxHeartbeats 6000000

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Coefficients := Fin 4 → ℝ

/-- The coordinate form of the quotient by the diagonal direction. -/
def coordinateDifference : Coefficients →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun t i := t i.castSucc - t 3
  map_add' t u := by
    funext i
    change (t i.castSucc + u i.castSucc) - (t 3 + u 3) =
      (t i.castSucc - t 3) + (u i.castSucc - u 3)
    ring
  map_smul' c t := by
    funext i
    change c * t i.castSucc - c * t 3 = c * (t i.castSucc - t 3)
    ring

/-- The actual linear map into Euclidean three-space used to define Z. -/
def L : Coefficients →ₗ[ℝ] E :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap.comp coordinateDifference

@[simp] theorem L_apply (t : Coefficients) (i : Fin 3) :
    L t i = t i.castSucc - t 3 := rfl

theorem L_surjective : Function.Surjective L := by
  intro x
  refine ⟨Fin.snoc (fun i : Fin 3 => x i) 0, ?_⟩
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  funext i
  change (Fin.snoc (fun j : Fin 3 => x j) 0 : Coefficients) i.castSucc -
    (Fin.snoc (fun j : Fin 3 => x j) 0 : Coefficients) (Fin.last 3) = x i
  simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_zero]

theorem L_continuous : Continuous L := L.continuous_of_finiteDimensional

def continuousL : Coefficients →L[ℝ] E := L.toContinuousLinearMap

theorem L_isOpenMap : IsOpenMap L :=
  L.isOpenMap_of_finiteDimensional L_surjective

/-- Standard coordinate vectors in the chosen Euclidean reference space. -/
def e (i : Fin 3) : E :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single i (1 : ℝ))

@[simp] theorem e_apply (i j : Fin 3) : e i j = (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j := rfl

/-- The four images of the coordinate generators of the source cube. -/
def generator (i : Fin 4) : E := L (Pi.single i (1 : ℝ))

theorem generator_first (i : Fin 3) : generator i.castSucc = e i := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  funext j
  change (Pi.single i.castSucc (1 : ℝ) : Coefficients) j.castSucc -
    (Pi.single i.castSucc (1 : ℝ) : Coefficients) (3 : Fin 4) = (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j
  fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply, Fin.ext_iff]

theorem generator_last : generator 3 = -(e 0 + e 1 + e 2) := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  funext j
  change (Pi.single (3 : Fin 4) (1 : ℝ) : Coefficients) j.castSucc -
    (Pi.single (3 : Fin 4) (1 : ℝ) : Coefficients) 3 =
      -((Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) j +
        (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) j +
        (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) j)
  fin_cases j <;> norm_num [Pi.single_apply, Fin.ext_iff]

theorem generators_balanced : generator 0 + generator 1 + generator 2 + generator 3 = 0 := by
  have h0 : generator 0 = e 0 := generator_first 0
  have h1 : generator 1 = e 1 := generator_first 1
  have h2 : generator 2 = e 2 := generator_first 2
  rw [h0,h1,h2,generator_last]
  exact add_neg_cancel _

def cube : Set Coefficients := Icc 0 1

/-- A full-dimensional compact convex reference zonotope. -/
def Z : Set E := L '' cube

theorem cube_compact : IsCompact cube := isCompact_Icc

theorem Z_compact : IsCompact Z := cube_compact.image L_continuous

theorem Z_closed : IsClosed Z := Z_compact.isClosed

theorem Z_convex : Convex ℝ Z :=
  (convex_Icc (0 : Coefficients) 1).linear_image L

def openCube : Set Coefficients := {t | ∀ i, 0 < t i ∧ t i < 1}

theorem openCube_isOpen : IsOpen openCube := by
  have he : openCube = ⋂ i : Fin 4, {t : Coefficients | 0 < t i ∧ t i < 1} := by
    ext t
    simp [openCube]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

theorem openCube_subset_cube : openCube ⊆ cube := by
  intro t ht
  exact ⟨fun i => (ht i).1.le, fun i => (ht i).2.le⟩

def halfPoint : Coefficients := fun _ => (1 / 2 : ℝ)

theorem halfPoint_mem_openCube : halfPoint ∈ openCube := by
  norm_num [openCube,halfPoint]

@[simp] theorem L_halfPoint : L halfPoint = 0 := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  funext i
  change halfPoint i.castSucc - halfPoint 3 = 0
  simp [halfPoint]

theorem zero_mem_interior_Z : (0 : E) ∈ interior Z := by
  have hO : IsOpen (L '' openCube) := L_isOpenMap openCube openCube_isOpen
  have hsub : L '' openCube ⊆ Z := image_mono openCube_subset_cube
  have hzero : (0 : E) ∈ L '' openCube :=
    ⟨halfPoint,halfPoint_mem_openCube,L_halfPoint⟩
  exact (interior_maximal hsub hO) hzero

theorem interior_Z_nonempty : (interior Z).Nonempty := ⟨0,zero_mem_interior_Z⟩

/-- One ambient homeomorphism carries the entire interior, body, and
frontier to the corresponding Euclidean unit-ball spaces. -/
theorem exists_ambient_ball_homeomorph :
    ∃ h : E ≃ₜ E,
      h '' interior Z = Metric.ball 0 1 ∧
      h '' Z = Metric.closedBall 0 1 ∧
      h '' frontier Z = Metric.sphere 0 1 := by
  obtain ⟨h,hi,hc,hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      Z_convex interior_Z_nonempty Z_compact.isBounded
  exact ⟨h,hi,by simpa only [Z_closed.closure_eq] using hc,hf⟩

def ambientBallHomeomorph : E ≃ₜ E := Classical.choose exists_ambient_ball_homeomorph

theorem ambientBallHomeomorph_image_frontier :
    ambientBallHomeomorph '' frontier Z = Metric.sphere (0 : E) 1 :=
  (Classical.choose_spec exists_ambient_ball_homeomorph).2.2

abbrev ReferenceSurface := ↥(frontier Z)

/-- A homeomorphism of the WHOLE reference frontier with the Euclidean
two-sphere. No theorem about the original Rauzy boundary follows here. -/
def frontierSphereHomeomorph : ReferenceSurface ≃ₜ Metric.sphere (0 : E) 1 :=
  (ambientBallHomeomorph.image (frontier Z)).trans
    (Homeomorph.setCongr ambientBallHomeomorph_image_frontier)

theorem reference_frontier_is_sphere :
    Nonempty (ReferenceSurface ≃ₜ Metric.sphere (0 : E) 1) :=
  ⟨frontierSphereHomeomorph⟩

end RauzyN4.R148Reference

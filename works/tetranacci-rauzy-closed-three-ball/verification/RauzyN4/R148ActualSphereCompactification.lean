import RauzyN4.OriginalBoundaryPunctureExhaustion
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! The actual stable plane is an open chart in the standard S³.
The map retains every original point through explicit coordinates and
stereographic projection.  Compact boundary stages therefore give actual
compact subsets of the ambient sphere.  This is an ambient compactification,
not a sphere homeomorphism for the fractal boundary or a ball theorem. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148ActualSphereCompactification
open BoundaryPunctureExhaustion
set_option autoImplicit false
set_option maxHeartbeats 4000000

def planeCoordinates (x : stablePlane) : Fin 3 → ℝ := fun i => x.val i.castSucc

def coordinatesPlane (t : Fin 3 → ℝ) : stablePlane :=
  ⟨![t 0, t 1, t 2, -(t 0 + t 1 + t 2)], by
    change t 0 + t 1 + t 2 + -(t 0 + t 1 + t 2) = 0
    ring⟩

theorem coordinatesPlane_planeCoordinates (x : stablePlane) :
    coordinatesPlane (planeCoordinates x) = x := by
  apply Subtype.ext
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · have hx := x.property
    change x.val 0 + x.val 1 + x.val 2 + x.val 3 = 0 at hx
    change -(x.val 0 + x.val 1 + x.val 2) = x.val 3
    linarith

theorem planeCoordinates_coordinatesPlane (t : Fin 3 → ℝ) :
    planeCoordinates (coordinatesPlane t) = t := by
  funext i
  fin_cases i <;> rfl

theorem planeCoordinates_continuous : Continuous planeCoordinates := by
  apply continuous_pi
  intro i
  exact (continuous_apply i.castSucc).comp continuous_subtype_val

theorem coordinatesPlane_continuous : Continuous coordinatesPlane := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [coordinatesPlane, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;> fun_prop

/-- The original subtype topology, with no replacement norm or metric. -/
def planeCoordinatesHomeomorph : stablePlane ≃ₜ (Fin 3 → ℝ) where
  toFun := planeCoordinates
  invFun := coordinatesPlane
  left_inv := coordinatesPlane_planeCoordinates
  right_inv := planeCoordinates_coordinatesPlane
  continuous_toFun := planeCoordinates_continuous
  continuous_invFun := coordinatesPlane_continuous

def planeEuclideanHomeomorph : stablePlane ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  planeCoordinatesHomeomorph.trans (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm

/-- A fixed ordinary point of the ambient sphere, not a fractal point. -/
def infinity : SphereThree :=
  ⟨sphereThreeNorthVector, by simpa [Metric.mem_sphere] using
    norm_sphereThreeNorthVector⟩

def spherePunctureHomeomorph (p : SphereThree) :
    ({p}ᶜ : Set SphereThree) ≃ₜ EuclideanSpace ℝ (Fin 3) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact (Homeomorph.setCongr (stereographic'_source (n := 3) p).symm).trans
    ((stereographic' 3 p).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := 3) p)).trans
        (Homeomorph.Set.univ _)))

/-- Every finite point of the compactified plane is an original plane point. -/
def planePuncturedSphereHomeomorph : stablePlane ≃ₜ ({infinity}ᶜ : Set SphereThree) :=
  planeEuclideanHomeomorph.trans (spherePunctureHomeomorph infinity).symm

def planeToSphere : C(stablePlane, SphereThree) where
  toFun x := (planePuncturedSphereHomeomorph x).val
  continuous_toFun := continuous_subtype_val.comp
    planePuncturedSphereHomeomorph.continuous

theorem planeToSphere_isOpenEmbedding : IsOpenEmbedding planeToSphere := by
  exact isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    planePuncturedSphereHomeomorph.isOpenEmbedding

theorem planeToSphere_injective : Function.Injective planeToSphere :=
  planeToSphere_isOpenEmbedding.injective

theorem planeToSphere_range : Set.range planeToSphere = ({infinity}ᶜ : Set SphereThree) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact (planePuncturedSphereHomeomorph x).property
  · intro hy
    obtain ⟨x, hx⟩ := planePuncturedSphereHomeomorph.surjective ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

theorem planeToSphere_ne_infinity (x : stablePlane) : planeToSphere x ≠ infinity :=
  (planePuncturedSphereHomeomorph x).property

def boundaryToSphere : C(BoundarySpace, SphereThree) :=
  planeToSphere.comp ⟨Subtype.val, continuous_subtype_val⟩

theorem boundaryToSphere_injective : Function.Injective boundaryToSphere :=
  planeToSphere_injective.comp Subtype.val_injective

def actualSphereBoundary : Set SphereThree := Set.range boundaryToSphere

theorem actualSphereBoundary_isCompact : IsCompact actualSphereBoundary := by
  simpa only [actualSphereBoundary, image_univ] using
    boundarySpace_isCompact.image boundaryToSphere.continuous

theorem actualSphereBoundary_isClosed : IsClosed actualSphereBoundary :=
  actualSphereBoundary_isCompact.isClosed

theorem infinity_not_mem_actualSphereBoundary : infinity ∉ actualSphereBoundary := by
  rintro ⟨x, hx⟩
  exact planeToSphere_ne_infinity x.val hx

def sphereClosedStage (p : BoundarySpace) (n : ℕ) : Set SphereThree :=
  boundaryToSphere '' An p n

theorem sphereClosedStage_isCompact (p : BoundarySpace) (n : ℕ) :
    IsCompact (sphereClosedStage p n) :=
  (isCompact_An p n).image boundaryToSphere.continuous

theorem sphereClosedStage_isClosed (p : BoundarySpace) (n : ℕ) :
    IsClosed (sphereClosedStage p n) := (sphereClosedStage_isCompact p n).isClosed

theorem sphereClosedStage_subset_boundary (p : BoundarySpace) (n : ℕ) :
    sphereClosedStage p n ⊆ actualSphereBoundary := by
  rintro y ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

/-- The preimage is the actual original exhaustion stage, not an abstract
homeomorphic replacement chosen independently at each index. -/
theorem sphereClosedStage_preimage (p : BoundarySpace) (n : ℕ) :
    boundaryToSphere ⁻¹' sphereClosedStage p n = An p n := by
  exact preimage_image_eq _ boundaryToSphere_injective

theorem boundaryToSphere_ne_infinity (p : BoundarySpace) :
    boundaryToSphere p ≠ infinity := planeToSphere_ne_infinity p.val

end RauzyN4.R148ActualSphereCompactification

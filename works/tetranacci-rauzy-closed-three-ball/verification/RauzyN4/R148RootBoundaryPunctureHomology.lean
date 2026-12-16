import RauzyN4.R148OriginalRootCellDisks
import RauzyN4.OriginalRootLocalH1Zero
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic

/-! A whole-perimeter-preserving model of every actual original root disk,
and contractibility of its WHOLE puncture at any actual perimeter point.

The boundary condition on the deleted point is essential.  Nothing here
asserts contractibility or H1-zero for an interior puncture.  In particular,
the standard disk punctured at its center is not covered by these statements.
No normalized-member marker package, deleted-member H1 certificate, remaining
member-H0 result, or ambient local disk filling is claimed by this module. -/

noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace RauzyN4.R148RootBoundaryPunctureHomology

open R148FiniteJordanProtection R148AlternatingMirroredMeshes

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

abbrev Plane2 := EuclideanSpace ℝ (Fin 2)
def unitDisk : Set Plane2 := Metric.closedBall 0 1
def unitCircle : Set Plane2 := Metric.sphere 0 1

/-- The full original root and its whole perimeter are identified.  The
perimeter is the existing original set in R4, not a new marked-point subset. -/
structure BoundaryFixedRootDiskModel (r : Fin 12) where
  homeomorph : ↥(rootContact r) ≃ₜ ↥unitDisk
  whole_perimeter : ∀ x : rootContact r,
    (homeomorph x : Plane2) ∈ unitCircle ↔ (x : R4) ∈ rootPerimeter r
  whole_inside : ∀ x : rootContact r,
    (homeomorph x : Plane2) ∈ Metric.ball (0 : Plane2) 1 ↔
      (rootBoundaryFaceHomeomorph r x : BoundarySpace) ∈ interior (boundaryFace r)

/-- The actual Cell is reselected with all its geometric identities.  This
does not use the bare, unannotated CA `rootClosedDiskHomeomorph` choice. -/
def boundaryFixedModel (r : Fin 12) : BoundaryFixedRootDiskModel r := by
  let D : Cell := Classical.choose (R148OriginalRootCellDisks.actual_root_cell_exists r)
  have hD : D.inside = interior (boundaryFace r) ∧
      D.outside = (boundaryFace r)ᶜ ∧
      range D.circle = frontier (boundaryFace r) ∧ D.closed = boundaryFace r :=
    Classical.choose_spec (R148OriginalRootCellDisks.actual_root_cell_exists r)
  obtain ⟨hI, _, hcircle, hclosed⟩ := hD
  let F := rootBoundaryFaceHomeomorph r
  let E : ↥D.closed ≃ₜ ↥(boundaryFace r) := Homeomorph.setCongr hclosed
  let H : ↥(rootContact r) ≃ₜ ↥unitDisk :=
    F.trans (E.symm.trans (cellClosedDiskHomeomorph D))
  refine ⟨H, ?_, ?_⟩
  · intro x
    change (cellClosedDiskHomeomorph D (E.symm (F x)) : Plane2) ∈
      Metric.sphere (0 : Plane2) 1 ↔ (x : R4) ∈ rootPerimeter r
    rw [cellClosedDiskHomeomorph_mem_sphere_iff, hcircle]
    exact boundaryFace_frontier_iff r (F x)
  · intro x
    change (cellClosedDiskHomeomorph D (E.symm (F x)) : Plane2) ∈
      Metric.ball (0 : Plane2) 1 ↔ (F x : BoundarySpace) ∈ interior (boundaryFace r)
    rw [cellClosedDiskHomeomorph_mem_ball_iff, hI]
    change (F x : BoundarySpace) ∈ interior (boundaryFace r) ↔
      (F x : BoundarySpace) ∈ interior (boundaryFace r)
    rfl

theorem boundaryFixedModel_mem_circle_iff (r : Fin 12) (x : rootContact r) :
    ((boundaryFixedModel r).homeomorph x : Plane2) ∈ unitCircle ↔
      (x : R4) ∈ rootPerimeter r :=
  (boundaryFixedModel r).whole_perimeter x

theorem boundaryFixedModel_mem_ball_iff (r : Fin 12) (x : rootContact r) :
    ((boundaryFixedModel r).homeomorph x : Plane2) ∈ Metric.ball (0 : Plane2) 1 ↔
      (rootBoundaryFaceHomeomorph r x : BoundarySpace) ∈ interior (boundaryFace r) :=
  (boundaryFixedModel r).whole_inside x

theorem boundaryFixedModel_perimeter_image (r : Fin 12) :
    (boundaryFixedModel r).homeomorph ''
        {x : rootContact r | (x : R4) ∈ rootPerimeter r} =
      {y : unitDisk | (y : Plane2) ∈ unitCircle} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (boundaryFixedModel_mem_circle_iff r x).mpr hx
  · intro hy
    change (y : Plane2) ∈ unitCircle at hy
    let H := (boundaryFixedModel r).homeomorph
    refine ⟨H.symm y, ?_, H.apply_symm_apply y⟩
    apply (boundaryFixedModel_mem_circle_iff r (H.symm y)).mp
    simpa only [H, Homeomorph.apply_symm_apply] using hy

theorem boundaryFixedModel_perimeter_preimage (r : Fin 12) :
    (fun x : rootContact r => ((boundaryFixedModel r).homeomorph x : Plane2)) ⁻¹'
        unitCircle =
      {x : rootContact r | (x : R4) ∈ rootPerimeter r} := by
  ext x
  exact boundaryFixedModel_mem_circle_iff r x

/-- The ambient image is the ENTIRE standard unit circle, including every
unmarked point; the codomain is not restricted to a finite marker set. -/
theorem boundaryFixedModel_perimeter_ambient_image (r : Fin 12) :
    (fun x : rootContact r => ((boundaryFixedModel r).homeomorph x : Plane2)) ''
        {x : rootContact r | (x : R4) ∈ rootPerimeter r} = unitCircle := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (boundaryFixedModel_mem_circle_iff r x).mpr hx
  · intro hy
    have hyD : y ∈ unitDisk :=
      Metric.mem_closedBall.mpr (Metric.mem_sphere.mp hy).le
    let H := (boundaryFixedModel r).homeomorph
    let u : unitDisk := ⟨y, hyD⟩
    have hvalue : (H (H.symm u) : Plane2) = y :=
      congrArg (fun z : unitDisk => (z : Plane2)) (H.apply_symm_apply u)
    refine ⟨H.symm u, ?_, hvalue⟩
    apply (boundaryFixedModel_mem_circle_iff r (H.symm u)).mp
    change (H (H.symm u) : Plane2) ∈ unitCircle
    rw [hvalue]
    exact hy

/-- A genuine geometric guard: the standard center is not a boundary point. -/
theorem center_not_mem_unitCircle : (0 : Plane2) ∉ unitCircle := by
  simp [unitCircle, Metric.mem_sphere]

def modelCenter (r : Fin 12) : rootContact r :=
  (boundaryFixedModel r).homeomorph.symm ⟨0, by simp [unitDisk]⟩

theorem modelCenter_not_mem_perimeter (r : Fin 12) :
    (modelCenter r : R4) ∉ rootPerimeter r := by
  intro hp
  have hs := (boundaryFixedModel_mem_circle_iff r (modelCenter r)).mpr hp
  have hz : ((boundaryFixedModel r).homeomorph (modelCenter r) : Plane2) = 0 := by
    change ((boundaryFixedModel r).homeomorph
      ((boundaryFixedModel r).homeomorph.symm ⟨0, by simp [unitDisk]⟩) : Plane2) = 0
    rw [Homeomorph.apply_symm_apply]
  exact center_not_mem_unitCircle (hz ▸ hs)

def diskPuncture (q : Plane2) : Set Plane2 := unitDisk \ {q}

/-- Removing a boundary point preserves convexity because the whole circle
consists of extreme points of this strictly convex closed Euclidean disk. -/
theorem diskBoundaryPuncture_convex (q : Plane2) (hq : q ∈ unitCircle) :
    Convex ℝ (diskPuncture q) := by
  have hext : q ∈ Set.extremePoints ℝ (Metric.closedBall (0 : Plane2) 1) :=
    StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : Plane2)
      (by norm_num : (1 : ℝ) ≠ 0) hq
  exact ((convex_closedBall (0 : Plane2) 1).mem_extremePoints_iff_convex_sdiff.mp hext).2

theorem zero_mem_diskBoundaryPuncture (q : Plane2) (hq : q ∈ unitCircle) :
    (0 : Plane2) ∈ diskPuncture q := by
  have hqne : q ≠ 0 := by
    intro he
    subst q
    exact center_not_mem_unitCircle hq
  exact ⟨by simp [unitDisk], hqne.symm⟩

theorem diskBoundaryPuncture_contractible (q : Plane2) (hq : q ∈ unitCircle) :
    ContractibleSpace ↥(diskPuncture q) :=
  (diskBoundaryPuncture_convex q hq).contractibleSpace
    ⟨0, zero_mem_diskBoundaryPuncture q hq⟩

section PunctureCarrier

variable {X : Type*} [TopologicalSpace X] (A : Set X) (p : A)

/-- The entire punctured subspace has exactly this ambient carrier. -/
theorem puncturedSubtype_image :
    (Subtype.val : A → X) '' ({p}ᶜ : Set A) = A \ {(p : X)} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, fun he => hz (Subtype.ext he)⟩
  · rintro ⟨hy, hne⟩
    exact ⟨⟨y, hy⟩, fun he => hne (congrArg (fun z : A => (z : X)) he), rfl⟩

def puncturedSubtypeCarrierHomeomorph :
    ↥({p}ᶜ : Set A) ≃ₜ ↥(A \ {(p : X)}) :=
  (Topology.IsEmbedding.subtypeVal.homeomorphImage ({p}ᶜ : Set A)).trans
    (Homeomorph.setCongr (puncturedSubtype_image A p))

end PunctureCarrier

/-- The full actual deleted root maps to the full standard deleted disk.
This homeomorphism exists for all points; contractibility below uses the
separate whole-perimeter theorem to restrict the point to the boundary. -/
def rootPunctureModel (r : Fin 12) (p : rootContact r) :
    ↥(OriginalIntegralHomology.puncturedRoot r p) ≃ₜ
      ↥(diskPuncture ((boundaryFixedModel r).homeomorph p : Plane2)) := by
  let H := (boundaryFixedModel r).homeomorph
  let E : ↥({p}ᶜ : Set (rootContact r)) ≃ₜ ↥({H p}ᶜ : Set unitDisk) :=
    H.subtype (fun x => ⟨fun hx he => hx (H.injective he),
      fun hx he => hx (congrArg H he)⟩)
  exact E.trans (puncturedSubtypeCarrierHomeomorph unitDisk (H p))

/-- An explicit whole-space model for the original R4 carrier deletion. -/
def rootContactPunctureHomeomorph (r : Fin 12) (p : rootContact r) :
    ↥(rootContact r \ {(p : R4)}) ≃ₜ
      ↥(diskPuncture ((boundaryFixedModel r).homeomorph p : Plane2)) :=
  (puncturedSubtypeCarrierHomeomorph (rootContact r) p).symm.trans
    (rootPunctureModel r p)

theorem original_root_boundary_puncture_contractible
    (r : Fin 12) (p : rootContact r) (hp : (p : R4) ∈ rootPerimeter r) :
    ContractibleSpace ↥(OriginalIntegralHomology.puncturedRoot r p) := by
  letI : ContractibleSpace
      ↥(diskPuncture ((boundaryFixedModel r).homeomorph p : Plane2)) :=
    diskBoundaryPuncture_contractible _ (boundaryFixedModel_mem_circle_iff r p |>.mpr hp)
  exact (rootPunctureModel r p).contractibleSpace

theorem rootContact_boundary_puncture_contractible
    (r : Fin 12) (p : R4) (hp : p ∈ rootPerimeter r) :
    ContractibleSpace ↥(rootContact r \ {p}) := by
  let q : rootContact r := ⟨p, rootPerimeter_subset_root r hp⟩
  letI : ContractibleSpace ↥({q}ᶜ : Set (rootContact r)) :=
    original_root_boundary_puncture_contractible r q hp
  exact (puncturedSubtypeCarrierHomeomorph (rootContact r) q).symm.contractibleSpace

/-- Actual integer singular homology, with all positive degrees retained. -/
theorem original_root_boundary_puncture_positive_homology_zero
    (r : Fin 12) (p : rootContact r) (hp : (p : R4) ∈ rootPerimeter r)
    (n : ℕ) (hn : n ≠ 0) :
    IsZero (OriginalIntegralHomology.puncturedRootHomology r p n) := by
  letI := original_root_boundary_puncture_contractible r p hp
  exact IntegerHomology.positive_isZero
    (TopCat.of ↥(OriginalIntegralHomology.puncturedRoot r p)) n hn

theorem original_root_boundary_puncture_H1_zero
    (r : Fin 12) (p : rootContact r) (hp : (p : R4) ∈ rootPerimeter r) :
    IsZero (OriginalIntegralHomology.puncturedRootHomology r p 1) :=
  original_root_boundary_puncture_positive_homology_zero r p hp 1 (by decide)

/-- Literal point-complement subtype interface for whole affine-root maps. -/
theorem rootBoundaryPointPuncture_contractible
    (r : Fin 12) (p : rootContact r) (hp : (p : R4) ∈ rootPerimeter r) :
    ContractibleSpace ↥({p}ᶜ : Set (rootContact r)) :=
  original_root_boundary_puncture_contractible r p hp

theorem rootBoundaryPointPuncture_positive_homology_zero
    (r : Fin 12) (p : rootContact r) (hp : (p : R4) ∈ rootPerimeter r)
    (n : ℕ) (hn : n ≠ 0) :
    IsZero (IntegerHomology.homology (TopCat.of ↥({p}ᶜ : Set (rootContact r))) n) :=
  original_root_boundary_puncture_positive_homology_zero r p hp n hn

theorem rootBoundaryPointPuncture_H1_zero
    (r : Fin 12) (p : rootContact r) (hp : (p : R4) ∈ rootPerimeter r) :
    IsZero (IntegerHomology.homology (TopCat.of ↥({p}ᶜ : Set (rootContact r))) 1) :=
  rootBoundaryPointPuncture_positive_homology_zero r p hp 1 (by decide)

theorem rootContact_boundary_puncture_positive_homology_zero
    (r : Fin 12) (p : R4) (hp : p ∈ rootPerimeter r) (n : ℕ) (hn : n ≠ 0) :
    IsZero (IntegerHomology.homology (TopCat.of ↥(rootContact r \ {p})) n) := by
  letI := rootContact_boundary_puncture_contractible r p hp
  exact IntegerHomology.positive_isZero (TopCat.of ↥(rootContact r \ {p})) n hn

theorem rootContact_boundary_puncture_H1_zero
    (r : Fin 12) (p : R4) (hp : p ∈ rootPerimeter r) :
    IsZero (IntegerHomology.homology (TopCat.of ↥(rootContact r \ {p})) 1) :=
  rootContact_boundary_puncture_positive_homology_zero r p hp 1 (by decide)

def original_root_boundary_puncture_H0_integer
    (r : Fin 12) (p : rootContact r) (hp : (p : R4) ∈ rootPerimeter r) :
    OriginalIntegralHomology.puncturedRootHomology r p 0 ≅ IntegerHomology.coefficients := by
  letI := original_root_boundary_puncture_contractible r p hp
  exact IntegerHomology.zeroIso (TopCat.of ↥(OriginalIntegralHomology.puncturedRoot r p))

def rootContact_boundary_puncture_H0_integer
    (r : Fin 12) (p : R4) (hp : p ∈ rootPerimeter r) :
    IntegerHomology.homology (TopCat.of ↥(rootContact r \ {p})) 0 ≅
      IntegerHomology.coefficients := by
  letI := rootContact_boundary_puncture_contractible r p hp
  exact IntegerHomology.zeroIso (TopCat.of ↥(rootContact r \ {p}))

theorem rootContact_boundary_puncture_isPathConnected
    (r : Fin 12) (p : R4) (hp : p ∈ rootPerimeter r) :
    IsPathConnected (rootContact r \ {p}) := by
  letI := rootContact_boundary_puncture_contractible r p hp
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem rootContact_boundary_puncture_reducedH0_zero
    (r : Fin 12) (p : R4) (hp : p ∈ rootPerimeter r) :
    IsZero (IntegerHomology.reducedZero (TopCat.of ↥(rootContact r \ {p}))) := by
  letI := rootContact_boundary_puncture_contractible r p hp
  exact IntegerHomology.reducedZero_isZero_of_pathConnected (TopCat.of ↥(rootContact r \ {p}))

end RauzyN4.R148RootBoundaryPunctureHomology

import RauzyN4.R148ReferenceJointExtensors
import RauzyN4.ClosedCarrierHomotopy
import RauzyN4.OriginalBoundaryRootIntersections
import Mathlib.Topology.Homotopy.Equiv

/-! A homotopy equivalence from the entire actual boundary to the Euclidean
two-sphere. Both directions are continuous maps respecting the twelve true
closed faces. The homotopies between the two composites and the respective
identity maps respect those same faces for every point and every time.

The maps use absolute extension on the actual full target intersections.
The finite root-family theorem establishes positivity of those intersections;
it does not replace the spaces by vertices or by a combinatorial realization.
This proves a homotopy equivalence only. It does not identify the two spaces
by a homeomorphism or establish disk, local-homology, or ball conclusions. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
namespace RauzyN4.BoundaryHomotopySphere
open R148Reference ClosedCarrierHomotopy
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem boundary_faces_cover : (⋃ r : Fin 12, boundaryFace r) = univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  obtain ⟨r, hr⟩ := boundaryFace_cover x
  exact mem_iUnion.mpr ⟨r, hr⟩

/-- Every positive actual intersection has a positive reference
intersection. The empty family is witnessed by an actual reference point. -/
theorem boundary_reference_positive (U : Finset (Fin 12))
    (hJ : (ClosedCarrier.joint boundaryFace U).Nonempty) :
    (ClosedCarrier.joint referenceFace U).Nonempty := by
  by_cases hU : U.Nonempty
  · have hA : U ∈ allowedRootFamilies :=
      (BoundaryRootIntersections.boundaryRootFaces_exact U).mpr ⟨hU, hJ⟩
    exact ((referenceRootFaces_exact U).mp hA).2
  · obtain ⟨x, _⟩ := referenceFace_nonempty 0
    refine ⟨x, ?_⟩
    intro r hr
    exact (hU ⟨r, hr⟩).elim

/-- The reverse positivity statement uses the same exact intersection
families. For the empty family, a point of an actual root interior suffices. -/
theorem reference_boundary_positive (U : Finset (Fin 12))
    (hJ : (ClosedCarrier.joint referenceFace U).Nonempty) :
    (ClosedCarrier.joint boundaryFace U).Nonempty := by
  by_cases hU : U.Nonempty
  · have hA : U ∈ allowedRootFamilies := (referenceRootFaces_exact U).mpr ⟨hU, hJ⟩
    exact ((BoundaryRootIntersections.boundaryRootFaces_exact U).mp hA).2
  · obtain ⟨x, _⟩ := boundaryFace_interior_nonempty 0
    refine ⟨x, ?_⟩
    intro r hr
    exact (hU ⟨r, hr⟩).elim

theorem boundary_joint_extensor (U : Finset (Fin 12)) (hU : U.Nonempty)
    (hJ : (ClosedCarrier.joint boundaryFace U).Nonempty) :
    TietzeExtension.{0,0} (ClosedCarrier.joint boundaryFace U) :=
  BoundaryRootIntersections.boundaryJoint_tietze hU hJ

theorem reference_joint_extensor (U : Finset (Fin 12)) (hU : U.Nonempty)
    (hJ : (ClosedCarrier.joint referenceFace U).Nonempty) :
    TietzeExtension.{0,0} (ClosedCarrier.joint referenceFace U) :=
  R148Reference.referenceJoint_tietze U hU
    ((referenceJoint_nonempty_iff_compatible U hU).mp hJ)

theorem exists_boundary_to_reference :
    ∃ f : C(BoundarySpace, ReferenceSurface),
      RespectsLabels boundaryFace referenceFace f := by
  exact exists_label_respecting_map boundaryFace referenceFace boundaryFace_isClosed
    boundary_faces_cover boundary_reference_positive reference_joint_extensor

theorem exists_reference_to_boundary :
    ∃ g : C(ReferenceSurface, BoundarySpace),
      RespectsLabels referenceFace boundaryFace g := by
  exact exists_label_respecting_map referenceFace boundaryFace referenceFace_closed
    referenceFace_covers reference_boundary_positive boundary_joint_extensor

/-- A continuous map on the entire actual boundary preserving every face
membership, including memberships on all multiple intersections. -/
def boundaryToReference : C(BoundarySpace, ReferenceSurface) :=
  Classical.choose exists_boundary_to_reference

theorem boundaryToReference_labels :
    RespectsLabels boundaryFace referenceFace boundaryToReference :=
  Classical.choose_spec exists_boundary_to_reference

/-- A continuous map in the reverse direction with the same label property. -/
def referenceToBoundary : C(ReferenceSurface, BoundarySpace) :=
  Classical.choose exists_reference_to_boundary

theorem referenceToBoundary_labels :
    RespectsLabels referenceFace boundaryFace referenceToBoundary :=
  Classical.choose_spec exists_reference_to_boundary

theorem boundary_composite_labels :
    RespectsLabels boundaryFace boundaryFace
      (referenceToBoundary.comp boundaryToReference) := by
  intro r x hx
  exact referenceToBoundary_labels r (boundaryToReference x)
    (boundaryToReference_labels r x hx)

theorem reference_composite_labels :
    RespectsLabels referenceFace referenceFace
      (boundaryToReference.comp referenceToBoundary) := by
  intro r x hx
  exact boundaryToReference_labels r (referenceToBoundary x)
    (referenceToBoundary_labels r x hx)

/-- Absolute extension on the full cylinder gives the actual-boundary
homotopy, retaining all face memberships throughout the time interval. -/
theorem exists_boundary_composite_homotopy :
    ∃ H : (referenceToBoundary.comp boundaryToReference).Homotopy
        (ContinuousMap.id BoundarySpace),
      ∀ t : unitInterval, ∀ r : Fin 12, ∀ x : BoundarySpace,
        x ∈ boundaryFace r → H (t, x) ∈ boundaryFace r := by
  have hid : RespectsLabels boundaryFace boundaryFace (ContinuousMap.id BoundarySpace) := by
    intro r x hx
    exact hx
  exact exists_label_respecting_homotopy boundaryFace boundaryFace boundaryFace_isClosed
    boundary_faces_cover (fun _ hJ => hJ) boundary_joint_extensor
    (referenceToBoundary.comp boundaryToReference) (ContinuousMap.id BoundarySpace)
    boundary_composite_labels hid

theorem exists_reference_composite_homotopy :
    ∃ H : (boundaryToReference.comp referenceToBoundary).Homotopy
        (ContinuousMap.id ReferenceSurface),
      ∀ t : unitInterval, ∀ r : Fin 12, ∀ x : ReferenceSurface,
        x ∈ referenceFace r → H (t, x) ∈ referenceFace r := by
  have hid : RespectsLabels referenceFace referenceFace (ContinuousMap.id ReferenceSurface) := by
    intro r x hx
    exact hx
  exact exists_label_respecting_homotopy referenceFace referenceFace referenceFace_closed
    referenceFace_covers (fun _ hJ => hJ) reference_joint_extensor
    (boundaryToReference.comp referenceToBoundary) (ContinuousMap.id ReferenceSurface)
    reference_composite_labels hid

def boundaryCompositeHomotopy :
    (referenceToBoundary.comp boundaryToReference).Homotopy (ContinuousMap.id BoundarySpace) :=
  Classical.choose exists_boundary_composite_homotopy

theorem boundaryCompositeHomotopy_labels (t : unitInterval) (r : Fin 12)
    (x : BoundarySpace) (hx : x ∈ boundaryFace r) :
    boundaryCompositeHomotopy (t, x) ∈ boundaryFace r :=
  Classical.choose_spec exists_boundary_composite_homotopy t r x hx

def referenceCompositeHomotopy :
    (boundaryToReference.comp referenceToBoundary).Homotopy (ContinuousMap.id ReferenceSurface) :=
  Classical.choose exists_reference_composite_homotopy

theorem referenceCompositeHomotopy_labels (t : unitInterval) (r : Fin 12)
    (x : ReferenceSurface) (hx : x ∈ referenceFace r) :
    referenceCompositeHomotopy (t, x) ∈ referenceFace r :=
  Classical.choose_spec exists_reference_composite_homotopy t r x hx

/-- The two true closed covers produce a homotopy equivalence of the entire
spaces, with the already constructed maps as its two directions. -/
def boundaryReferenceHomotopyEquiv : BoundarySpace ≃ₕ ReferenceSurface where
  toFun := boundaryToReference
  invFun := referenceToBoundary
  left_inv := ⟨boundaryCompositeHomotopy⟩
  right_inv := ⟨referenceCompositeHomotopy⟩

theorem boundary_reference_maps_and_homotopies :
    ∃ (f : C(BoundarySpace, ReferenceSurface)) (g : C(ReferenceSurface, BoundarySpace)),
      RespectsLabels boundaryFace referenceFace f ∧
      RespectsLabels referenceFace boundaryFace g ∧
      (g.comp f).Homotopic (ContinuousMap.id BoundarySpace) ∧
      (f.comp g).Homotopic (ContinuousMap.id ReferenceSurface) :=
  ⟨boundaryToReference, referenceToBoundary, boundaryToReference_labels,
    referenceToBoundary_labels, ⟨boundaryCompositeHomotopy⟩, ⟨referenceCompositeHomotopy⟩⟩

theorem boundary_homotopy_equivalent_reference :
    Nonempty (BoundarySpace ≃ₕ ReferenceSurface) :=
  ⟨boundaryReferenceHomotopyEquiv⟩

/-- Compose with the already proved homeomorphism from the entire
reference frontier to the Euclidean unit sphere. -/
def boundarySphereHomotopyEquiv : BoundarySpace ≃ₕ Metric.sphere (0 : E) 1 :=
  boundaryReferenceHomotopyEquiv.trans frontierSphereHomeomorph.toHomotopyEquiv

theorem boundary_homotopy_equivalent_sphere :
    Nonempty (BoundarySpace ≃ₕ Metric.sphere (0 : E) 1) :=
  ⟨boundarySphereHomotopyEquiv⟩

end RauzyN4.BoundaryHomotopySphere

import RauzyN4.R148DiskTraceContractions
import RauzyN4.R148ActualFirstMacroOpenRetention

/-! The FIRST literal macro new-pair-to-old2 attachment, restricted to its
actual ten-cell open region.  A closed triple tie disappears, but the
remaining full root4 trace contains its entire intrinsic open disk and
has a genuine contraction.  No assertion about the other seven old cells, full predecessor family, old pi1
surjection, open-side local 1-LC, tameness, or ball conclusion is inferred. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148ActualFirstMacroOpenAttachment
open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroTripleWitness
open R148ActualFirstMacroOpenRetention R148ActualRecursivePortRootIdentifications
open R148ActualRecursiveOpenDiskPorts R148RootBoundaryPunctureHomology
open R148ActualRecursiveOpenPortPieceContractions R148DiskTraceContractions
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

/-- Actual equality of the two ambient word maps at EVERY point. -/
theorem first_macro_equal_scale_pair_frame (z : stablePlane) :
    wordHomeomorph (word firstMacroNew0) z =
      wordHomeomorph (word firstMacroOld2) (planeLatticeShift (rootAt 4) z) :=
  wordHomeomorph_comp_planeLatticeShift _ _ _ (by decide) (by decide) z

/-- The entire two-tile ambient neighborhood is retained, not just its
contact points. -/
theorem first_macro_pair_image :
    wordHomeomorph (word firstMacroOld2) ''
      (planeTranslate 0 ∪ planeTranslate (rootAt 4)) =
        planeCell firstMacroOld2 ∪ planeCell firstMacroNew0 := by
  have h0 : wordHomeomorph (word firstMacroOld2) '' planeTranslate 0 =
      planeCell firstMacroOld2 := (planeCell_eq_homeomorph_image firstMacroOld2).symm
  have h1 : wordHomeomorph (word firstMacroOld2) '' planeTranslate (rootAt 4) =
      planeCell firstMacroNew0 := by
    rw [← planeLatticeShift_tile (rootAt_a3 4),image_image,
      planeCell_eq_homeomorph_image firstMacroNew0]
    exact Set.image_congr (fun z _ => (first_macro_equal_scale_pair_frame z).symm)
  rw [image_union,h0,h1]

theorem first_macro_pair_subset_ten_cells :
    planeCell firstMacroOld2 ∪ planeCell firstMacroNew0 ⊆ firstCutUnion := by
  rw [first_cut_union_eq_ten_complete_cells]
  rintro x (hx | hx)
  · exact mem_iUnion.mpr ⟨2,hx⟩
  · exact mem_iUnion.mpr ⟨0,hx⟩

/-- Every intrinsic root-interior point is retained in the actual open
region.  Rim points are deliberately NOT asserted all retained. -/
theorem first_macro_root4_intrinsic_retained (x : rootContact 4)
    (hx : x ∈ rootIntrinsicInterior 4) :
    (firstMacroCrossPieceRootHomeomorph x : stablePlane) ∈ firstMacroU0 := by
  rw [firstMacroCrossPieceRootHomeomorph_apply]
  have h := intrinsic_root_mem_pair_interior 4 x hx
  have hi : wordHomeomorph (word firstMacroOld2) (rootPointPlane 4 x) ∈
      wordHomeomorph (word firstMacroOld2) ''
        interior (planeTranslate 0 ∪ planeTranslate (rootAt 4)) := ⟨_,h,rfl⟩
  rw [(wordHomeomorph (word firstMacroOld2)).image_interior,
    first_macro_pair_image] at hi
  exact interior_mono first_macro_pair_subset_ten_cells hi

/-- The complete retained part of the actual root4 cross-piece. -/
def firstRootCut : Set stablePlane :=
  (planeCell firstMacroNew0 ∩ planeCell firstMacroOld2) ∩ firstMacroU0

/-- Full attachment of both actual new cells to this actual old cell. -/
def firstAttachment : Set stablePlane :=
  ((planeCell firstMacroNew0 ∪ planeCell firstMacroNew1) ∩
    planeCell firstMacroOld2) ∩ firstMacroU0

theorem first_attachment_eq_root_cut : firstAttachment = firstRootCut := by
  unfold firstAttachment firstRootCut
  rw [union_inter_distrib_right,union_inter_distrib_right,
    first_tie_second_cross_piece_open_cut_eq_empty,union_empty]

/-- Whole closed-disk coordinates use the existing boundary-fixed model,
followed by the exact root4-to-whole-cross-piece Homeomorph. -/
def firstDiskMap : ↥ModelDisk ≃ₜ
    ↥(planeCell firstMacroNew0 ∩ planeCell firstMacroOld2) :=
  (boundaryFixedModel 4).homeomorph.symm.trans firstMacroCrossPieceRootHomeomorph

theorem firstDiskMap_value (u : ↥ModelDisk) :
    (firstDiskMap u : stablePlane) =
      wordHomeomorph (word firstMacroOld2)
        (rootPlaneHomeomorph 4 ((boundaryFixedModel 4).homeomorph.symm u)) :=
  firstMacroCrossPieceRootHomeomorph_apply _

/-- This is the geometric premise of the reusable radial trace lemma,
now proved for the literal original macro rather than supplied by a caller. -/
theorem first_model_open_disk_retained :
    modelOpenDisk ⊆ traceDomain firstDiskMap firstMacroU0 := by
  intro u hu
  apply first_macro_root4_intrinsic_retained
  change (rootBoundaryFaceHomeomorph 4
    ((boundaryFixedModel 4).homeomorph.symm u) : BoundarySpace) ∈
      interior (boundaryFace 4)
  apply (boundaryFixedModel_mem_ball_iff 4 _).mp
  have hu' : (u : ModelPlane) ∈ Metric.ball (0 : ModelPlane) 1 := hu
  simpa only [Homeomorph.apply_symm_apply] using hu'

def firstRootCutCoordinates : ↥(traceDomain firstDiskMap firstMacroU0) ≃ₜ ↥firstRootCut :=
  traceHomeomorph firstDiskMap firstMacroU0

theorem firstRootCutCoordinates_value (u : ↥(traceDomain firstDiskMap firstMacroU0)) :
    (firstRootCutCoordinates u : stablePlane) = (firstDiskMap u : stablePlane) := rfl

def firstRootCutCentre : ↥firstRootCut :=
  traceCentre firstDiskMap firstMacroU0 first_model_open_disk_retained

def firstRootCutContraction : (ContinuousMap.id ↥firstRootCut).Homotopy
    (ContinuousMap.const ↥firstRootCut firstRootCutCentre) :=
  traceContraction firstDiskMap firstMacroU0 first_model_open_disk_retained

theorem firstRootCutContraction_fixed (t : unitInterval) :
    firstRootCutContraction (t,firstRootCutCentre) = firstRootCutCentre :=
  traceContraction_fixed firstDiskMap firstMacroU0 first_model_open_disk_retained t

theorem firstRootCutContraction_positive (t : unitInterval) (ht : 0 < (t : ℝ))
    (x : ↥firstRootCut) :
    (firstRootCutContraction (t,x) : stablePlane) ∈
      (fun u : ↥ModelDisk => (firstDiskMap u : stablePlane)) '' modelOpenDisk :=
  traceContraction_positive firstDiskMap firstMacroU0 first_model_open_disk_retained t ht x

theorem first_root_cut_contractible : ContractibleSpace ↥firstRootCut :=
  trace_contractible firstDiskMap firstMacroU0 first_model_open_disk_retained

theorem first_attachment_contractible : ContractibleSpace ↥firstAttachment := by
  rw [first_attachment_eq_root_cut]
  exact first_root_cut_contractible

theorem first_attachment_simplyConnected : SimplyConnectedSpace ↥firstAttachment := by
  letI := first_attachment_contractible
  infer_instance

theorem first_attachment_isPathConnected : IsPathConnected firstAttachment := by
  letI := first_attachment_contractible
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem first_attachment_components_subsingleton :
    Subsingleton (ConnectedComponents ↥firstAttachment) := by
  letI := first_attachment_contractible
  infer_instance

/-- The supplied entire original circle is filled in the very same
attachment.  Neither a closed carrier nor a graph replaces the open trace. -/
theorem first_attachment_circle_filling (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ firstAttachment) :
    ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ firstAttachment := by
  rw [first_attachment_eq_root_cut] at hf ⊢
  exact trace_circle_filling firstDiskMap firstMacroU0 first_model_open_disk_retained f hf

/-- The completed disk has one positive ambient buffer inside this literal
U0. This radius may depend on f; it is NOT the uniform source delta of
actual_local_core_maps_zero. -/
theorem first_attachment_buffered_circle_filling (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ firstAttachment) :
    ∃ F : C(PathDisk.Disk,stablePlane), ∃ ρ : ℝ, 0 < ρ ∧
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ firstAttachment ∧ Metric.cthickening ρ (range F) ⊆ firstMacroU0 := by
  obtain ⟨F,htrace,hF⟩ := first_attachment_circle_filling f hf
  have hFU : range F ⊆ firstMacroU0 := fun x hx => (hF hx).2
  obtain ⟨ρ,hρ,hbuffer⟩ := (isCompact_range F.continuous).exists_cthickening_subset_open
    (show IsOpen firstMacroU0 from isOpen_interior) hFU
  exact ⟨F,ρ,hρ,htrace,hF,hbuffer⟩

/-- Nonemptiness and contractibility of the whole retained attachment do
not require the vanished closed triple tie to survive. -/
theorem first_macro_open_attachment_classification :
    firstAttachment.Nonempty ∧ ContractibleSpace ↥firstAttachment ∧
      (firstTieTriple ∩ firstMacroU0 = ∅) ∧
      ((planeCell firstMacroNew1 ∩ planeCell firstMacroOld2) ∩ firstMacroU0 = ∅) :=
  ⟨first_attachment_isPathConnected.nonempty,first_attachment_contractible,
    first_tie_triple_open_cut_eq_empty,first_tie_second_cross_piece_open_cut_eq_empty⟩

end RauzyN4.R148ActualFirstMacroOpenAttachment

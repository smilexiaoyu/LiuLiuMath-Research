import RauzyN4.R148ActualFirstMacroFourContacts

/-! Full intrinsic root2 retention and a contraction of the WHOLE second
open trace in the same ten-cell U0. No unknown retention premise remains.
Together with DX's root4 trace this will classify TWO old predecessors. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualSecondMacroOpenTrace
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortRootIdentifications
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroOpenRetention
open R148ActualFirstMacroFourContacts R148ActualFirstMacroOpenAttachment
open R148ActualRecursiveOpenDiskPorts R148RootBoundaryPunctureHomology
open R148ActualRecursiveOpenPortPieceContractions R148DiskTraceContractions
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

/-- The actual equal-scale two-tile neighborhood for old3/new1. -/
theorem second_macro_pair_image :
    wordHomeomorph (word firstMacroOld3) ''
      (planeTranslate 0 ∪ planeTranslate (rootAt 2)) =
      planeCell firstMacroOld3 ∪ planeCell firstMacroNew1 :=
  equal_scale_pair_image firstMacroOld3 firstMacroNew1 2 (by decide) (by decide)

theorem second_macro_pair_subset_ten_cells :
    planeCell firstMacroOld3 ∪ planeCell firstMacroNew1 ⊆ firstCutUnion := by
  rw [first_cut_union_eq_ten_complete_cells]
  rintro x (hx | hx)
  · exact mem_iUnion.mpr ⟨3,hx⟩
  · exact mem_iUnion.mpr ⟨1,hx⟩

theorem second_macro_root2_intrinsic_retained (x : rootContact 2)
    (hx : x ∈ rootIntrinsicInterior 2) :
    (secondMacroRootHomeomorph x : stablePlane) ∈ firstMacroU0 := by
  rw [secondMacroRootHomeomorph_value]
  have hi : wordHomeomorph (word firstMacroOld3) (rootPointPlane 2 x) ∈
      wordHomeomorph (word firstMacroOld3) ''
        interior (planeTranslate 0 ∪ planeTranslate (rootAt 2)) :=
    ⟨_,intrinsic_root_mem_pair_interior 2 x hx,rfl⟩
  rw [(wordHomeomorph (word firstMacroOld3)).image_interior,second_macro_pair_image] at hi
  exact interior_mono second_macro_pair_subset_ten_cells hi

def secondRootCut : Set stablePlane :=
  (planeCell firstMacroNew1 ∩ planeCell firstMacroOld3) ∩ firstMacroU0

def secondAttachment : Set stablePlane :=
  ((planeCell firstMacroNew0 ∪ planeCell firstMacroNew1) ∩
    planeCell firstMacroOld3) ∩ firstMacroU0

theorem second_attachment_eq_root_cut : secondAttachment = secondRootCut := by
  unfold secondAttachment secondRootCut
  rw [union_inter_distrib_right,union_inter_distrib_right,
    first_off_diagonal_open_contacts_empty.1,empty_union]

def secondDiskMap : ↥ModelDisk ≃ₜ
    ↥(planeCell firstMacroNew1 ∩ planeCell firstMacroOld3) :=
  (boundaryFixedModel 2).homeomorph.symm.trans secondMacroRootHomeomorph

theorem secondDiskMap_value (u : ↥ModelDisk) :
    (secondDiskMap u : stablePlane) = wordHomeomorph (word firstMacroOld3)
      (rootPointPlane 2 ((boundaryFixedModel 2).homeomorph.symm u)) := rfl

theorem second_model_open_disk_retained :
    modelOpenDisk ⊆ traceDomain secondDiskMap firstMacroU0 := by
  intro u hu
  apply second_macro_root2_intrinsic_retained
  change (rootBoundaryFaceHomeomorph 2
    ((boundaryFixedModel 2).homeomorph.symm u) : BoundarySpace) ∈ interior (boundaryFace 2)
  apply (boundaryFixedModel_mem_ball_iff 2 _).mp
  have hu' : (u : ModelPlane) ∈ Metric.ball (0 : ModelPlane) 1 := hu
  simpa only [Homeomorph.apply_symm_apply] using hu'

def secondRootCutCoordinates :
    ↥(traceDomain secondDiskMap firstMacroU0) ≃ₜ ↥secondRootCut :=
  traceHomeomorph secondDiskMap firstMacroU0

def secondRootCutCentre : ↥secondRootCut :=
  traceCentre secondDiskMap firstMacroU0 second_model_open_disk_retained

def secondRootCutContraction : (ContinuousMap.id ↥secondRootCut).Homotopy
    (ContinuousMap.const ↥secondRootCut secondRootCutCentre) :=
  traceContraction secondDiskMap firstMacroU0 second_model_open_disk_retained

theorem secondRootCutContraction_fixed (t : unitInterval) :
    secondRootCutContraction (t,secondRootCutCentre) = secondRootCutCentre :=
  traceContraction_fixed secondDiskMap firstMacroU0 second_model_open_disk_retained t

theorem secondRootCutContraction_positive (t : unitInterval) (ht : 0 < (t : ℝ))
    (x : ↥secondRootCut) :
    (secondRootCutContraction (t,x) : stablePlane) ∈
      (fun u : ↥ModelDisk => (secondDiskMap u : stablePlane)) '' modelOpenDisk :=
  traceContraction_positive secondDiskMap firstMacroU0 second_model_open_disk_retained t ht x

theorem second_root_cut_contractible : ContractibleSpace ↥secondRootCut :=
  trace_contractible secondDiskMap firstMacroU0 second_model_open_disk_retained

theorem second_attachment_contractible : ContractibleSpace ↥secondAttachment := by
  rw [second_attachment_eq_root_cut]
  exact second_root_cut_contractible

theorem second_root_cut_isPathConnected : IsPathConnected secondRootCut := by
  letI := second_root_cut_contractible
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem second_root_cut_circle_filling (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ secondRootCut) :
    ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ secondRootCut :=
  trace_circle_filling secondDiskMap firstMacroU0 second_model_open_disk_retained f hf

end RauzyN4.R148ActualSecondMacroOpenTrace

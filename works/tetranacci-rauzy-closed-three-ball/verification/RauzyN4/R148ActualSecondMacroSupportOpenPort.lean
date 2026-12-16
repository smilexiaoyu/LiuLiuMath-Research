import RauzyN4.R148ActualSecondMacroLiteralCells
import RauzyN4.R148ActualFirstMacroFourContacts

/-! The literal second macro's two new whole cells have a complete root2
contact. Its entire intrinsic disk is retained in every ambient interior
whose closed region contains the two whole cells. The actual open trace,
including every retained rim point, has a constructed contraction and an
exact-boundary continuous disk filling. This treats this one actual port;
it supplies no local open-side fundamental-group zero map. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualSecondMacroSupportOpenPort
open OriginalStopping AffineCylinderInteriors
open R148ActualSecondMacroLiteralCells R148ActualFirstMacroFourContacts
open R148ActualRecursivePortRootIdentifications R148ActualRecursiveOpenDiskPorts
open R148ActualRecursiveOpenPortPieceContractions R148DiskTraceContractions
open R148OriginalRootCellDisks R148RootBoundaryPunctureHomology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

/-- The support contains both complete original three-dimensional cells. -/
def secondSupport : Set stablePlane :=
  planeCell secondMacroNew1 ∪ planeCell secondMacroNew0

def secondNewContact : Set stablePlane :=
  planeCell secondMacroNew0 ∩ planeCell secondMacroNew1

theorem second_new_pair_integer_certificate :
    (word secondMacroNew0).length = (word secondMacroNew1).length ∧
    wordShift (word secondMacroNew0) = wordShift (word secondMacroNew1) +
      (integerM^[(word secondMacroNew1).length]) (rootAt 2) := by
  decide

theorem second_new_pair_whole_root2 :
    secondNewContact = wordHomeomorph (word secondMacroNew1) '' planeRoot 2 :=
  equal_scale_pair_root secondMacroNew1 secondMacroNew0 2
    second_new_pair_integer_certificate.1 second_new_pair_integer_certificate.2

theorem second_support_whole_pair_image :
    wordHomeomorph (word secondMacroNew1) ''
      (planeTranslate 0 ∪ planeTranslate (rootAt 2)) = secondSupport :=
  equal_scale_pair_image secondMacroNew1 secondMacroNew0 2
    second_new_pair_integer_certificate.1 second_new_pair_integer_certificate.2

def secondNewContactRootHomeomorph : ↥(rootContact 2) ≃ₜ ↥secondNewContact :=
  (rootPlaneHomeomorph 2).trans
    (((wordHomeomorph (word secondMacroNew1)).image (planeRoot 2)).trans
      (Homeomorph.setCongr second_new_pair_whole_root2.symm))

theorem secondNewContactRootHomeomorph_value (x : rootContact 2) :
    (secondNewContactRootHomeomorph x : stablePlane) =
      wordHomeomorph (word secondMacroNew1) (rootPointPlane 2 x) := rfl

/-- The inclusion of the ENTIRE intrinsic disk is proved from whole-cell
geometry, before invoking the general radial trace contraction. -/
theorem second_new_root_intrinsic_retained (P0 : Set stablePlane)
    (hP0 : secondSupport ⊆ P0) (x : rootContact 2)
    (hx : x ∈ rootIntrinsicInterior 2) :
    (secondNewContactRootHomeomorph x : stablePlane) ∈ interior P0 := by
  rw [secondNewContactRootHomeomorph_value]
  have hi : wordHomeomorph (word secondMacroNew1) (rootPointPlane 2 x) ∈
      wordHomeomorph (word secondMacroNew1) ''
        interior (planeTranslate 0 ∪ planeTranslate (rootAt 2)) :=
    ⟨_, intrinsic_root_mem_pair_interior 2 x hx, rfl⟩
  rw [(wordHomeomorph (word secondMacroNew1)).image_interior,
    second_support_whole_pair_image] at hi
  exact interior_mono hP0 hi

def secondNewContactDiskMap : ↥ModelDisk ≃ₜ ↥secondNewContact :=
  (boundaryFixedModel 2).homeomorph.symm.trans secondNewContactRootHomeomorph

theorem second_new_model_open_disk_retained (P0 : Set stablePlane)
    (hP0 : secondSupport ⊆ P0) :
    modelOpenDisk ⊆ traceDomain secondNewContactDiskMap (interior P0) := by
  intro u hu
  apply second_new_root_intrinsic_retained P0 hP0
  change (rootBoundaryFaceHomeomorph 2
    ((boundaryFixedModel 2).homeomorph.symm u) : BoundarySpace) ∈
      interior (boundaryFace 2)
  apply (boundaryFixedModel_mem_ball_iff 2 _).mp
  have hu' : (u : ModelPlane) ∈ Metric.ball (0 : ModelPlane) 1 := hu
  simpa only [Homeomorph.apply_symm_apply] using hu'

def secondOpenPort (P0 : Set stablePlane) : Set stablePlane :=
  secondNewContact ∩ interior P0

def secondOpenPortCentre (P0 : Set stablePlane) (hP0 : secondSupport ⊆ P0) :
    ↥(secondOpenPort P0) :=
  traceCentre secondNewContactDiskMap (interior P0)
    (second_new_model_open_disk_retained P0 hP0)

def secondOpenPortContraction (P0 : Set stablePlane) (hP0 : secondSupport ⊆ P0) :
    (ContinuousMap.id ↥(secondOpenPort P0)).Homotopy
      (ContinuousMap.const _ (secondOpenPortCentre P0 hP0)) :=
  traceContraction secondNewContactDiskMap (interior P0)
    (second_new_model_open_disk_retained P0 hP0)

theorem second_open_port_contractible (P0 : Set stablePlane)
    (hP0 : secondSupport ⊆ P0) : ContractibleSpace ↥(secondOpenPort P0) :=
  trace_contractible secondNewContactDiskMap (interior P0)
    (second_new_model_open_disk_retained P0 hP0)

theorem second_open_port_simplyConnected (P0 : Set stablePlane)
    (hP0 : secondSupport ⊆ P0) : SimplyConnectedSpace ↥(secondOpenPort P0) := by
  letI := second_open_port_contractible P0 hP0
  infer_instance

theorem second_open_port_isPathConnected (P0 : Set stablePlane)
    (hP0 : secondSupport ⊆ P0) : IsPathConnected (secondOpenPort P0) := by
  letI := second_open_port_contractible P0 hP0
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem second_open_port_exact_circle_filling (P0 : Set stablePlane)
    (hP0 : secondSupport ⊆ P0) (f : C(PathDisk.Sphere, stablePlane))
    (hf : range f ⊆ secondOpenPort P0) :
    ∃ F : C(PathDisk.Disk, stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ secondOpenPort P0 :=
  trace_circle_filling secondNewContactDiskMap (interior P0)
    (second_new_model_open_disk_retained P0 hP0) f hf

theorem second_support_subset_fourteen_cells : secondSupport ⊆ secondCutUnion := by
  rw [second_cut_union_eq_fourteen_complete_cells]
  rintro x (hx | hx)
  · exact mem_iUnion.mpr ⟨9, hx⟩
  · exact mem_iUnion.mpr ⟨2, hx⟩

theorem second_literal_new_open_port_contractible :
    ContractibleSpace ↥(secondOpenPort secondCutUnion) :=
  second_open_port_contractible secondCutUnion second_support_subset_fourteen_cells

theorem second_literal_new_open_port_exact_circle_filling
    (f : C(PathDisk.Sphere, stablePlane))
    (hf : range f ⊆ secondOpenPort secondCutUnion) :
    ∃ F : C(PathDisk.Disk, stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ secondOpenPort secondCutUnion :=
  second_open_port_exact_circle_filling secondCutUnion
    second_support_subset_fourteen_cells f hf

end RauzyN4.R148ActualSecondMacroSupportOpenPort

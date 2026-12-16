import RauzyN4.R148ActualSecondMacroFirstCrossContacts
import RauzyN4.R148ActualSecondMacroSecondCrossContacts
import RauzyN4.R148SecondReturnCarrierModels
import RauzyN4.R148ReturnColourSaturation
import RauzyN4.R148DiskTraceContractions
import Mathlib.Tactic

/-!
Actual open retention for four complete single-disk return contacts in the
literal second macro, and for both complete disks of its return21/1 contact.
Every integer frame and whole-cell inclusion is about the frozen actual
words.  The root9 ports use complete nonzero-colour exclusions before an
open neighbourhood is mapped into their two whole cells.

The resulting radial trace contractions include all retained rim points.
The two return21/1 disk traces cover its actual open contact and give at
most two path components; their common closed arc is not assumed retained.
No fundamental-group map for an ambient attachment is asserted.

Author staging candidate: Lean has not been run by this worker.
-/
noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualSecondMacroReturnOpenPorts
open OriginalStopping AffineCylinderInteriors Coloured.Common
open R148ActualRecursivePortRootIdentifications
open R148ActualRecursiveOpenDiskPorts
open R148ActualFirstMacroFourContacts R148FullReturnContactNormalization
open R148ActualSecondMacroLiteralCells
open R148ActualSecondMacroFirstCrossContacts R148ActualSecondMacroSecondCrossContacts
open R148SecondReturnCarrierModels R148ReturnColourSaturation
open R148ActualRecursiveOpenPortPieceContractions R148DiskTraceContractions
open R148OriginalRootCellDisks R148RootBoundaryPunctureHomology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Ports 0--3 are the complete contacts 21/0, 21/0, 31/0, 24/1.
Ports 4--5 are the two complete root disks in the actual 21/1 contact. -/
def returnPortRoot : Fin 6 → Fin 12 := ![8,8,9,9,11,10]

def returnPortNew : Fin 6 → OriginalStopping.Blocks :=
  ![secondMacroNew0,secondMacroNew1,secondMacroNew0,secondMacroNew0,
    secondMacroNew0,secondMacroNew0]

def returnPortOldIndex : Fin 6 → Fin 14 := ![4,11,11,8,5,5]

def returnPortOld (i : Fin 6) : OriginalStopping.Blocks :=
  secondCutCell (returnPortOldIndex i)

def returnPortFrame : Fin 6 → OriginalStopping.Blocks :=
  ![secondMacroNew0 ++ [0],secondMacroNew1 ++ [0],
    secondCutCell 11,secondCutCell 8,
    secondMacroNew0 ++ [0,0],secondMacroNew0 ++ [1]]

def returnPortCarrier (i : Fin 6) : Set stablePlane :=
  wordHomeomorph (word (returnPortFrame i)) '' planeRoot (returnPortRoot i)

def returnPortContact (i : Fin 6) : Set stablePlane :=
  planeCell (returnPortNew i) ∩ planeCell (returnPortOld i)

/-- Both complete original three-dimensional cells, including all aliases. -/
def returnPortSupport (i : Fin 6) : Set stablePlane :=
  planeCell (returnPortNew i) ∪ planeCell (returnPortOld i)

private theorem actual_image_planeBranch (short long : PairWord) (q : Z4)
    (S : Set stablePlane)
    (hlen : long.length = short.length + 1)
    (hshift : wordShift long = wordShift short + (integerM^[short.length]) q) :
    wordHomeomorph short '' (planeBranch q '' S) = wordHomeomorph long '' S := by
  ext x
  constructor
  · rintro ⟨z,⟨y,hy,hyz⟩,hzx⟩
    refine ⟨y,hy,?_⟩
    exact (wordHomeomorph_comp_planeBranch short long q hlen hshift y).trans
      ((congrArg (wordHomeomorph short) hyz).trans hzx)
  · rintro ⟨y,hy,hyx⟩
    exact ⟨planeBranch q y,⟨y,hy,rfl⟩,
      (wordHomeomorph_comp_planeBranch short long q hlen hshift y).symm.trans hyx⟩

/-- Only complete appended blocks are used for the whole-cell inclusion. -/
private theorem complete_cell_append_subset (b c : OriginalStopping.Blocks) :
    planeCell (b ++ c) ⊆ planeCell b := by
  intro x hx
  change (x : R4) ∈ cylinder (b ++ c) at hx
  change (x : R4) ∈ cylinder b
  obtain ⟨tail,hlegal,hcode⟩ := hx
  refine ⟨prefixRight (word c) tail,?_,?_⟩
  · simpa only [word_append,prefixRight_append] using hlegal
  · simpa only [word_append,prefixRight_append] using hcode

theorem return_port0_whole_contact : returnPortContact 0 = returnPortCarrier 0 := by
  change planeCell secondMacroNew0 ∩ planeCell (secondOldCell 3) =
    wordHomeomorph (word (secondMacroNew0 ++ [0])) '' planeRoot 8
  rw [second_new0_old3_whole_return,return21_zero_whole_root8]
  exact actual_image_planeBranch (word secondMacroNew0)
    (word (secondMacroNew0 ++ [0])) 0 (planeRoot 8) (by decide) (by decide)

theorem return_port1_whole_contact : returnPortContact 1 = returnPortCarrier 1 := by
  change planeCell secondMacroNew1 ∩ planeCell (secondCutCell 11) =
    wordHomeomorph (word (secondMacroNew1 ++ [0])) '' planeRoot 8
  rw [second_new1_old11_whole_return21,return21_zero_whole_root8]
  exact actual_image_planeBranch (word secondMacroNew1)
    (word (secondMacroNew1 ++ [0])) 0 (planeRoot 8) (by decide) (by decide)

theorem return_port2_whole_contact : returnPortContact 2 = returnPortCarrier 2 := by
  change planeCell secondMacroNew0 ∩ planeCell (secondOldCell 9) =
    wordHomeomorph (word (secondCutCell 11)) '' planeRoot 9
  rw [second_new0_old9_whole_return,return31_zero_whole_root9]
  exact actual_image_planeBranch (word secondMacroNew0)
    (word (secondCutCell 11)) (Coloured.Kernel.carryVector 31)
    (planeRoot 9) (by decide) (by decide)

theorem return_port3_whole_contact : returnPortContact 3 = returnPortCarrier 3 := by
  change planeCell secondMacroNew0 ∩ planeCell (secondOldCell 7) =
    wordHomeomorph (word (secondCutCell 8)) '' planeRoot 9
  rw [second_new0_old7_whole_return,return24_one_whole_root9]
  calc
    _ = wordHomeomorph (word (secondMacroNew0 ++ [0])) ''
        (planeBranch (Coloured.Kernel.carryVector 31) '' planeRoot 9) :=
      actual_image_planeBranch (word secondMacroNew0)
        (word (secondMacroNew0 ++ [0])) 0
        (planeBranch (Coloured.Kernel.carryVector 31) '' planeRoot 9)
        (by decide) (by decide)
    _ = _ := actual_image_planeBranch (word (secondMacroNew0 ++ [0]))
      (word (secondCutCell 8)) (Coloured.Kernel.carryVector 31)
      (planeRoot 9) (by decide) (by decide)

theorem first_four_return_ports_whole_contacts (i : Fin 6) (hi : i.val < 4) :
    returnPortContact i = returnPortCarrier i := by
  fin_cases i
  · exact return_port0_whole_contact
  · exact return_port1_whole_contact
  · exact return_port2_whole_contact
  · exact return_port3_whole_contact
  · norm_num at hi
  · norm_num at hi

/-- The entire 21/1 carrier is a union of these two actual root images. -/
theorem return21_one_actual_whole_two_disks :
    planeCell secondMacroNew0 ∩ planeCell (secondCutCell 5) =
      returnPortCarrier 4 ∪ returnPortCarrier 5 := by
  change planeCell secondMacroNew0 ∩ planeCell (secondOldCell 4) = _
  rw [second_new0_old4_whole_return,return21_one_whole_two_roots,image_union]
  apply congrArg₂ (fun A B : Set stablePlane => A ∪ B)
  · change wordHomeomorph (word secondMacroNew0) ''
      (planeBranch 0 '' (planeBranch 0 '' planeRoot 11)) =
        wordHomeomorph (word (secondMacroNew0 ++ [0,0])) '' planeRoot 11
    calc
      _ = wordHomeomorph (word (secondMacroNew0 ++ [0])) ''
          (planeBranch 0 '' planeRoot 11) :=
        actual_image_planeBranch (word secondMacroNew0)
          (word (secondMacroNew0 ++ [0])) 0 (planeBranch 0 '' planeRoot 11)
          (by decide) (by decide)
      _ = _ := actual_image_planeBranch (word (secondMacroNew0 ++ [0]))
        (word (secondMacroNew0 ++ [0,0])) 0 (planeRoot 11) (by decide) (by decide)
  · change wordHomeomorph (word secondMacroNew0) ''
      (planeBranch intE0 '' (planeBranch 0 '' planeRoot 10)) =
        wordHomeomorph (word (secondMacroNew0 ++ [1])) '' planeRoot 10
    calc
      _ = wordHomeomorph (word secondMacroNew0 ++ [(true,true)]) ''
          (planeBranch 0 '' planeRoot 10) :=
        actual_image_planeBranch (word secondMacroNew0)
          (word secondMacroNew0 ++ [(true,true)]) intE0
          (planeBranch 0 '' planeRoot 10) (by decide) (by decide)
      _ = _ := actual_image_planeBranch (word secondMacroNew0 ++ [(true,true)])
        (word (secondMacroNew0 ++ [1])) 0 (planeRoot 10) (by decide) (by decide)

def fullPairPort : Fin 4 → Fin 6 := ![0,1,4,5]
def fullPairSuffix : Fin 4 → OriginalStopping.Blocks := ![[0],[0],[0,0],[1]]

/-- Literal full-pair integer frames, proved by the kernel's finite evaluator. -/
theorem full_pair_integer_certificates :
    ∀ j : Fin 4,
      (word (returnPortOld (fullPairPort j))).length =
        (word (returnPortFrame (fullPairPort j))).length ∧
      wordShift (word (returnPortOld (fullPairPort j))) =
        wordShift (word (returnPortFrame (fullPairPort j))) +
        (integerM^[(word (returnPortFrame (fullPairPort j))).length])
          (rootAt (returnPortRoot (fullPairPort j))) := by
  decide

theorem full_pair_frame_is_complete_subcell :
    ∀ j : Fin 4, returnPortFrame (fullPairPort j) =
      returnPortNew (fullPairPort j) ++ fullPairSuffix j := by
  decide

theorem full_pair_image_subset_whole_support (j : Fin 4) :
    wordHomeomorph (word (returnPortFrame (fullPairPort j))) ''
      (planeTranslate 0 ∪ planeTranslate (rootAt (returnPortRoot (fullPairPort j)))) ⊆
        returnPortSupport (fullPairPort j) := by
  rw [equal_scale_pair_image _ _ _
    (full_pair_integer_certificates j).1 (full_pair_integer_certificates j).2]
  rintro x (hx | hx)
  · apply Or.inl
    rw [full_pair_frame_is_complete_subcell j] at hx
    exact complete_cell_append_subset _ _ hx
  · exact Or.inr hx

private theorem image_interior_mem {E S : Set stablePlane}
    (e : stablePlane ≃ₜ stablePlane) {x : stablePlane}
    (hx : x ∈ interior E) (himage : e '' E ⊆ S) : e x ∈ interior S := by
  have hp : e x ∈ e '' interior E := ⟨x,hx,rfl⟩
  rw [e.image_interior] at hp
  exact interior_mono himage hp

theorem full_pair_root_intrinsic_retained (j : Fin 4) (P0 : Set stablePlane)
    (hP0 : returnPortSupport (fullPairPort j) ⊆ P0)
    (x : rootContact (returnPortRoot (fullPairPort j)))
    (hx : x ∈ rootIntrinsicInterior (returnPortRoot (fullPairPort j))) :
    wordHomeomorph (word (returnPortFrame (fullPairPort j)))
      (rootPointPlane (returnPortRoot (fullPairPort j)) x) ∈ interior P0 :=
  image_interior_mem _ (intrinsic_root_mem_pair_interior _ x hx)
    ((full_pair_image_subset_whole_support j).trans hP0)

def root9Old : Fin 2 → OriginalStopping.Blocks := ![secondCutCell 11,secondCutCell 8]
def root9RetainedSuffix : Fin 2 → OriginalStopping.Blocks := ![[1],[0,1]]

/-- Every right-side colour except zero is genuinely empty for the full root. -/
theorem root9_right_colour_certificate :
    ∀ a b : Coloured.Colour, b ∉ ({0} : Finset Coloured.Colour) →
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId 9 a b) := by
  decide

theorem root9_intrinsic_zero_neighbour (x : rootContact 9)
    (hx : x ∈ rootIntrinsicInterior 9) :
    rootPointPlane 9 x ∈ interior (rootZeroNeighbour 9) := by
  have hi := intrinsic_root_retainedPair_interior 9
    ({0} : Finset Coloured.Colour) root9_right_colour_certificate x hx
  simpa [retainedPair,rootZeroNeighbour] using hi

/-- The full shifted zero-colour side, not a selected address or point. -/
private theorem shifted_zero_point (y : stablePlane)
    (hy : (y : R4) - latticeVec (rootAt 9) ∈ Coloured.tile 0) :
    ∃ z : stablePlane, z ∈ planeTranslate 0 ∧
      y = planeLatticeShift (rootAt 9) (planeBranch 0 z) := by
  obtain ⟨z,hz,he⟩ := hy
  let zp : stablePlane := ⟨z,originalTile_subset_plane hz⟩
  refine ⟨zp,?_,?_⟩
  · simpa only [planeTranslate,translatedTile_zero,mem_setOf_eq] using hz
  · apply Subtype.ext
    change (y : R4) = proj (rootAt 9) + (proj 0 + H z)
    rw [proj_zero,zero_add,proj_on_a3 (rootAt_a3 9)]
    change H z = (y : R4) - latticeVec (rootAt 9) at he
    rw [he]
    abel

theorem root9_shifted_zero_integer_certificates :
    ∀ j : Fin 2,
      (word (secondMacroNew0 ++ root9RetainedSuffix j)).length =
        (word (root9Old j)).length + 1 ∧
      wordShift (word (secondMacroNew0 ++ root9RetainedSuffix j)) =
        wordShift (word (root9Old j)) +
        (integerM^[(word (root9Old j)).length]) (rootAt 9) := by
  decide

theorem root9_shifted_zero_actual_frame (j : Fin 2) (z : stablePlane) :
    wordHomeomorph (word (root9Old j))
      (planeLatticeShift (rootAt 9) (planeBranch 0 z)) =
        wordHomeomorph (word (secondMacroNew0 ++ root9RetainedSuffix j)) z := by
  rw [planeLatticeShift_branch_zero]
  exact (wordHomeomorph_comp_planeBranch (word (root9Old j))
    (word (secondMacroNew0 ++ root9RetainedSuffix j)) (rootAt 9)
    (root9_shifted_zero_integer_certificates j).1
    (root9_shifted_zero_integer_certificates j).2 z).symm

theorem root9_zero_neighbour_image_subset (j : Fin 2) :
    wordHomeomorph (word (root9Old j)) '' rootZeroNeighbour 9 ⊆
      planeCell secondMacroNew0 ∪ planeCell (root9Old j) := by
  rintro y ⟨x,hx,rfl⟩
  rcases hx with hx | hx
  · exact Or.inr ((planeCell_eq_homeomorph_image (root9Old j)).symm ▸ ⟨x,hx,rfl⟩)
  · obtain ⟨z,hz,rfl⟩ := shifted_zero_point x hx
    rw [root9_shifted_zero_actual_frame]
    exact Or.inl (complete_cell_append_subset secondMacroNew0 (root9RetainedSuffix j)
      ((planeCell_eq_homeomorph_image (secondMacroNew0 ++ root9RetainedSuffix j)).symm ▸
        ⟨z,hz,rfl⟩))

theorem root9_actual_port_intrinsic_retained (j : Fin 2) (P0 : Set stablePlane)
    (hP0 : planeCell secondMacroNew0 ∪ planeCell (root9Old j) ⊆ P0)
    (x : rootContact 9) (hx : x ∈ rootIntrinsicInterior 9) :
    wordHomeomorph (word (root9Old j)) (rootPointPlane 9 x) ∈ interior P0 :=
  image_interior_mem _ (root9_intrinsic_zero_neighbour x hx)
    ((root9_zero_neighbour_image_subset j).trans hP0)

def returnPortRootHomeomorph (i : Fin 6) :
    ↥(rootContact (returnPortRoot i)) ≃ₜ ↥(returnPortCarrier i) :=
  (rootPlaneHomeomorph (returnPortRoot i)).trans
    ((wordHomeomorph (word (returnPortFrame i))).image (planeRoot (returnPortRoot i)))

theorem returnPortRootHomeomorph_value (i : Fin 6)
    (x : rootContact (returnPortRoot i)) :
    (returnPortRootHomeomorph i x : stablePlane) =
      wordHomeomorph (word (returnPortFrame i)) (rootPointPlane (returnPortRoot i) x) := rfl

/-- Intrinsic retention is deduced from the six actual whole-cell geometries. -/
theorem return_port_root_intrinsic_retained (i : Fin 6) (P0 : Set stablePlane)
    (hP0 : returnPortSupport i ⊆ P0) (x : rootContact (returnPortRoot i))
    (hx : x ∈ rootIntrinsicInterior (returnPortRoot i)) :
    (returnPortRootHomeomorph i x : stablePlane) ∈ interior P0 := by
  rw [returnPortRootHomeomorph_value]
  fin_cases i
  · exact full_pair_root_intrinsic_retained 0 P0 hP0 x hx
  · exact full_pair_root_intrinsic_retained 1 P0 hP0 x hx
  · exact root9_actual_port_intrinsic_retained 0 P0 hP0 x hx
  · exact root9_actual_port_intrinsic_retained 1 P0 hP0 x hx
  · exact full_pair_root_intrinsic_retained 2 P0 hP0 x hx
  · exact full_pair_root_intrinsic_retained 3 P0 hP0 x hx

def returnPortDiskMap (i : Fin 6) : ↥ModelDisk ≃ₜ ↥(returnPortCarrier i) :=
  (boundaryFixedModel (returnPortRoot i)).homeomorph.symm.trans (returnPortRootHomeomorph i)

theorem return_port_model_open_disk_retained (i : Fin 6) (P0 : Set stablePlane)
    (hP0 : returnPortSupport i ⊆ P0) :
    modelOpenDisk ⊆ traceDomain (returnPortDiskMap i) (interior P0) := by
  intro u hu
  apply return_port_root_intrinsic_retained i P0 hP0
  change (rootBoundaryFaceHomeomorph (returnPortRoot i)
    ((boundaryFixedModel (returnPortRoot i)).homeomorph.symm u) : BoundarySpace) ∈
      interior (boundaryFace (returnPortRoot i))
  apply (boundaryFixedModel_mem_ball_iff (returnPortRoot i) _).mp
  have hu' : (u : ModelPlane) ∈ Metric.ball (0 : ModelPlane) 1 := hu
  simpa only [Homeomorph.apply_symm_apply] using hu'

/-- The exact carrier trace, including every point of its rim lying in int(P0). -/
def returnOpenPort (i : Fin 6) (P0 : Set stablePlane) : Set stablePlane :=
  returnPortCarrier i ∩ interior P0

theorem first_four_return_open_ports_are_actual (i : Fin 6) (hi : i.val < 4)
    (P0 : Set stablePlane) :
    returnPortContact i ∩ interior P0 = returnOpenPort i P0 := by
  rw [first_four_return_ports_whole_contacts i hi]
  rfl

def returnOpenPortCentre (i : Fin 6) (P0 : Set stablePlane)
    (hP0 : returnPortSupport i ⊆ P0) : ↥(returnOpenPort i P0) :=
  traceCentre (returnPortDiskMap i) (interior P0)
    (return_port_model_open_disk_retained i P0 hP0)

def returnOpenPortContraction (i : Fin 6) (P0 : Set stablePlane)
    (hP0 : returnPortSupport i ⊆ P0) :
    (ContinuousMap.id ↥(returnOpenPort i P0)).Homotopy
      (ContinuousMap.const _ (returnOpenPortCentre i P0 hP0)) :=
  traceContraction (returnPortDiskMap i) (interior P0)
    (return_port_model_open_disk_retained i P0 hP0)

theorem return_open_port_contractible (i : Fin 6) (P0 : Set stablePlane)
    (hP0 : returnPortSupport i ⊆ P0) : ContractibleSpace ↥(returnOpenPort i P0) :=
  trace_contractible (returnPortDiskMap i) (interior P0)
    (return_port_model_open_disk_retained i P0 hP0)

theorem return_open_port_isPathConnected (i : Fin 6) (P0 : Set stablePlane)
    (hP0 : returnPortSupport i ⊆ P0) : IsPathConnected (returnOpenPort i P0) := by
  letI := return_open_port_contractible i P0 hP0
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem return_open_port_exact_circle_filling (i : Fin 6) (P0 : Set stablePlane)
    (hP0 : returnPortSupport i ⊆ P0) (f : C(PathDisk.Sphere, stablePlane))
    (hf : range f ⊆ returnOpenPort i P0) :
    ∃ F : C(PathDisk.Disk, stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ returnOpenPort i P0 :=
  trace_circle_filling (returnPortDiskMap i) (interior P0)
    (return_port_model_open_disk_retained i P0 hP0) f hf

theorem return_port_support_subset_literal (i : Fin 6) :
    returnPortSupport i ⊆ secondCutUnion := by
  rw [second_cut_union_eq_fourteen_complete_cells]
  rintro x (hx | hx)
  · have hnew : returnPortNew i =
        secondCutCell ((![2,9,2,2,2,2] : Fin 6 → Fin 14) i) := by
      fin_cases i <;> rfl
    rw [hnew] at hx
    exact mem_iUnion.mpr ⟨_,hx⟩
  · exact mem_iUnion.mpr ⟨returnPortOldIndex i,hx⟩

theorem return_literal_open_ports_contractible (i : Fin 6) :
    ContractibleSpace ↥(returnOpenPort i secondCutUnion) :=
  return_open_port_contractible i secondCutUnion (return_port_support_subset_literal i)

theorem return_literal_open_ports_isPathConnected (i : Fin 6) :
    IsPathConnected (returnOpenPort i secondCutUnion) :=
  return_open_port_isPathConnected i secondCutUnion (return_port_support_subset_literal i)

def mixed21OneOpenPort (P0 : Set stablePlane) : Set stablePlane :=
  (planeCell secondMacroNew0 ∩ planeCell (secondCutCell 5)) ∩ interior P0

theorem mixed21_one_open_port_eq_two_traces (P0 : Set stablePlane) :
    mixed21OneOpenPort P0 = returnOpenPort 4 P0 ∪ returnOpenPort 5 P0 := by
  change (planeCell secondMacroNew0 ∩ planeCell (secondCutCell 5)) ∩ interior P0 =
    (returnPortCarrier 4 ∩ interior P0) ∪ (returnPortCarrier 5 ∩ interior P0)
  rw [return21_one_actual_whole_two_disks,union_inter_distrib_right]

/-- Two actual points cover the whole mixed open contact by JoinedIn.
This gives at most two path components without retaining the common arc. -/
theorem mixed21_one_open_port_two_path_components (P0 : Set stablePlane)
    (hP0 : returnPortSupport 4 ⊆ P0) :
    ∃ a b : stablePlane, a ∈ mixed21OneOpenPort P0 ∧ b ∈ mixed21OneOpenPort P0 ∧
      ∀ x ∈ mixed21OneOpenPort P0,
        JoinedIn (mixed21OneOpenPort P0) a x ∨ JoinedIn (mixed21OneOpenPort P0) b x := by
  let a : ↥(returnOpenPort 4 P0) := returnOpenPortCentre 4 P0 hP0
  let b : ↥(returnOpenPort 5 P0) := returnOpenPortCentre 5 P0 hP0
  have h4 : returnOpenPort 4 P0 ⊆ mixed21OneOpenPort P0 := by
    rw [mixed21_one_open_port_eq_two_traces]
    exact subset_union_left
  have h5 : returnOpenPort 5 P0 ⊆ mixed21OneOpenPort P0 := by
    rw [mixed21_one_open_port_eq_two_traces]
    exact subset_union_right
  refine ⟨(a : stablePlane),(b : stablePlane),h4 a.property,h5 b.property,?_⟩
  intro x hx
  rw [mixed21_one_open_port_eq_two_traces] at hx
  rcases hx with hx | hx
  · exact Or.inl (((return_open_port_isPathConnected 4 P0 hP0).joinedIn
      _ a.property _ hx).mono h4)
  · exact Or.inr (((return_open_port_isPathConnected 5 P0 hP0).joinedIn
      _ b.property _ hx).mono h5)

theorem mixed21_one_literal_open_port_two_path_components :
    ∃ a b : stablePlane, a ∈ mixed21OneOpenPort secondCutUnion ∧
      b ∈ mixed21OneOpenPort secondCutUnion ∧
      ∀ x ∈ mixed21OneOpenPort secondCutUnion,
        JoinedIn (mixed21OneOpenPort secondCutUnion) a x ∨
          JoinedIn (mixed21OneOpenPort secondCutUnion) b x :=
  mixed21_one_open_port_two_path_components secondCutUnion
    (return_port_support_subset_literal 4)

end RauzyN4.R148ActualSecondMacroReturnOpenPorts

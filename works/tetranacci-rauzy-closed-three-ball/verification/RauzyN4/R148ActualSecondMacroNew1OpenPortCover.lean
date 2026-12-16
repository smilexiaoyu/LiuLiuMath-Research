import RauzyN4.R148ActualSecondMacroSecondCrossContacts
import RauzyN4.R148ActualSecondMacroReturnOpenPorts
import RauzyN4.R148SecondReturnCarrierModels
import RauzyN4.R148DiskTraceContractions
import RauzyN4.R148RootBoundaryPunctureHomology
import Mathlib.Tactic

/-!
Actual finite open-contact family for `secondMacroNew1` against the twelve
selected old cells.  The family is indexed by the frozen old-index order
`[0,1,3,4,5,6,7,8,10,11,12,13]`; empty members are retained in the index so
that the equality with the actual finite contact union is literal.

The five potentially nonempty members are treated by their actual whole
models: the balanced and return36 members are subsingletons, return21/0 is
the complete port 1, and the root5/root4 members use the integer
equal-scale-pair image and the intrinsic root-interior retention theorem.
No arbitrary open-component or disk-retention hypothesis is introduced.
This module does not assert a statement for the other new cell, all
predecessors, or an ambient fundamental group.
-/

noncomputable section
open Set Topology
open scoped Classical

namespace RauzyN4.R148ActualSecondMacroNew1OpenPortCover

open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortRootIdentifications
open R148ActualRecursiveOpenDiskPorts
open R148ActualSecondMacroSecondCrossContacts
open R148ActualSecondMacroLiteralCells
open R148ActualFirstMacroFourContacts
open R148ActualSecondMacroReturnOpenPorts
open R148SecondReturnCarrierModels
open R148DiskTraceContractions
open R148RootBoundaryPunctureHomology
open R148ActualRecursiveOpenPortPieceContractions
open R148FullReturnContactNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The open cut of one exact old-contact entry. -/
def secondNew1OldOpenContact (P0 : Set stablePlane) (k : Fin 12) :
    Set stablePlane :=
  (planeCell secondMacroNew1 ∩
      planeCell (secondCutCell (secondOldIndex k))) ∩ interior P0

/-- The open cut of one exact whole-model entry. -/
def secondNew1OldOpenModel (P0 : Set stablePlane) (k : Fin 12) :
    Set stablePlane := secondNew1OldModel k ∩ interior P0

/-- The actual finite new1 attachment against the selected old cells. -/
def secondNew1OpenAttachment (P0 : Set stablePlane) : Set stablePlane :=
  ⋃ k : Fin 12, secondNew1OldOpenContact P0 k

/-- The finite PC family; empty entries are intentionally retained. -/
def secondNew1PCFamily (P0 : Set stablePlane) : Fin 12 → Set stablePlane :=
  secondNew1OldOpenModel P0

theorem secondNew1_old_open_contact_eq_model (P0 : Set stablePlane)
    (k : Fin 12) :
    secondNew1OldOpenContact P0 k = secondNew1OldOpenModel P0 k := by
  unfold secondNew1OldOpenContact secondNew1OldOpenModel
  rw [second_new1_all_old_contacts]

theorem secondNew1_open_attachment_eq_pcFamily (P0 : Set stablePlane) :
    secondNew1OpenAttachment P0 = ⋃ k : Fin 12, secondNew1PCFamily P0 k := by
  change (⋃ k : Fin 12, secondNew1OldOpenContact P0 k) =
    ⋃ k : Fin 12, secondNew1OldOpenModel P0 k
  ext x
  constructor
  · intro hx
    obtain ⟨k,hx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨k,
      (secondNew1_old_open_contact_eq_model P0 k).subset hx⟩
  · intro hx
    obtain ⟨k,hx⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨k,
      (secondNew1_old_open_contact_eq_model P0 k).symm.subset hx⟩

/-- The same union written as the selected whole contact followed by the
interior cut.  This is the finite actual-cover statement used downstream. -/
def secondNew1SelectedWholeContact : Set stablePlane :=
  ⋃ k : Fin 12,
    (planeCell secondMacroNew1 ∩
      planeCell (secondCutCell (secondOldIndex k)))

theorem secondNew1_open_attachment_eq_selected_inter (P0 : Set stablePlane) :
    secondNew1OpenAttachment P0 =
      secondNew1SelectedWholeContact ∩ interior P0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨k,hx⟩ := mem_iUnion.mp hx
    exact ⟨mem_iUnion.mpr ⟨k,hx.1⟩,hx.2⟩
  · intro hx
    obtain ⟨hxS,hxP⟩ := hx
    obtain ⟨k,hxk⟩ := mem_iUnion.mp hxS
    exact mem_iUnion.mpr ⟨k,⟨hxk,hxP⟩⟩

/-- A general image of a subsingleton remains a subsingleton. -/
private theorem image_subsingleton {α β : Type*} (f : α → β)
    (S : Set α) (hS : S.Subsingleton) : (f '' S).Subsingleton := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact congrArg f (hS ha hb)

private theorem inter_subsingleton_left {S T : Set stablePlane}
    (hS : S.Subsingleton) : (S ∩ T).Subsingleton := by
  intro x hx y hy
  exact hS hx.1 hy.1

private theorem nonempty_subsingleton_isPathConnected (S : Set stablePlane)
    (hS : S.Nonempty) (hsub : S.Subsingleton) : IsPathConnected S := by
  obtain ⟨x,hx⟩ := hS
  have heq : S = {x} := by
    ext y
    constructor
    · intro hy
      exact mem_singleton_iff.mpr (hsub hy hx)
    · intro hy
      have hyx : y = x := mem_singleton_iff.mp hy
      simpa [hyx] using hx
  rw [heq]
  exact isPathConnected_singleton _

private theorem secondBalancedPointCarrier_subsingleton (q : Z4) :
    (secondBalancedPointCarrier q).Subsingleton := by
  intro x hx y hy
  change (x : R4) ∈ ({balancedPoint q} : Set R4) at hx
  change (y : R4) ∈ ({balancedPoint q} : Set R4) at hy
  apply Subtype.ext
  exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm

theorem secondNew1_balanced_model_subsingleton :
    (secondNew1OldModel 2).Subsingleton := by
  change (wordHomeomorph (word (secondCutCell 3)) ''
    secondBalancedPointCarrier (Coloured.Kernel.carryVector 27)).Subsingleton
  exact image_subsingleton _ _
    (secondBalancedPointCarrier_subsingleton _)

theorem secondNew1_return36_model_subsingleton :
    (secondNew1OldModel 10).Subsingleton := by
  change (wordHomeomorph (word secondMacroNew1) ''
    returnOverlap 36 0).Subsingleton
  apply image_subsingleton
  rw [return36_zero_whole_singleton]
  exact subsingleton_singleton

private theorem image_interior_mem {E S : Set stablePlane}
    (e : stablePlane ≃ₜ stablePlane) {x : stablePlane}
    (hx : x ∈ interior E) (himage : e '' E ⊆ S) : e x ∈ interior S := by
  have hp : e x ∈ e '' interior E := ⟨x,hx,rfl⟩
  rw [e.image_interior] at hp
  exact interior_mono himage hp

def rootCarrier (base : OriginalStopping.Blocks) (r : Fin 12) :
    Set stablePlane := wordHomeomorph (word base) '' planeRoot r

def rootCarrierHomeomorph (base : OriginalStopping.Blocks) (r : Fin 12) :
    ↥(rootContact r) ≃ₜ ↥(rootCarrier base r) :=
  (rootPlaneHomeomorph r).trans
    ((wordHomeomorph (word base)).image (planeRoot r))

theorem rootCarrierHomeomorph_value (base : OriginalStopping.Blocks)
    (r : Fin 12) (x : rootContact r) :
    (rootCarrierHomeomorph base r x : stablePlane) =
      wordHomeomorph (word base) (rootPointPlane r x) := rfl

theorem root_carrier_intrinsic_retained
    (base other : OriginalStopping.Blocks) (r : Fin 12)
    (hl : (word other).length = (word base).length)
    (hs : wordShift (word other) = wordShift (word base) +
      (integerM^[(word base).length]) (rootAt r))
    (P0 : Set stablePlane)
    (hP0 : planeCell base ∪ planeCell other ⊆ P0)
    (x : rootContact r) (hx : x ∈ rootIntrinsicInterior r) :
    (rootCarrierHomeomorph base r x : stablePlane) ∈ interior P0 := by
  rw [rootCarrierHomeomorph_value]
  exact image_interior_mem _ (intrinsic_root_mem_pair_interior _ x hx)
    ((equal_scale_pair_image base other r hl hs).subset.trans hP0)

def rootCarrierDiskMap (base : OriginalStopping.Blocks) (r : Fin 12) :
    ↥ModelDisk ≃ₜ ↥(rootCarrier base r) :=
  (boundaryFixedModel r).homeomorph.symm.trans
    (rootCarrierHomeomorph base r)

theorem root_carrier_model_open_disk_retained
    (base other : OriginalStopping.Blocks) (r : Fin 12)
    (hl : (word other).length = (word base).length)
    (hs : wordShift (word other) = wordShift (word base) +
      (integerM^[(word base).length]) (rootAt r))
    (P0 : Set stablePlane)
    (hP0 : planeCell base ∪ planeCell other ⊆ P0) :
    modelOpenDisk ⊆ traceDomain (rootCarrierDiskMap base r) (interior P0) := by
  intro u hu
  apply root_carrier_intrinsic_retained base other r hl hs P0 hP0
  change (rootBoundaryFaceHomeomorph r
    ((boundaryFixedModel r).homeomorph.symm u) : BoundarySpace) ∈
      interior (boundaryFace r)
  apply (boundaryFixedModel_mem_ball_iff r _).mp
  have hu' : (u : ModelPlane) ∈ Metric.ball (0 : ModelPlane) 1 := hu
  simpa only [Homeomorph.apply_symm_apply] using hu'

theorem root_carrier_open_isPathConnected
    (base other : OriginalStopping.Blocks) (r : Fin 12)
    (hl : (word other).length = (word base).length)
    (hs : wordShift (word other) = wordShift (word base) +
      (integerM^[(word base).length]) (rootAt r))
    (P0 : Set stablePlane)
    (hP0 : planeCell base ∪ planeCell other ⊆ P0) :
    IsPathConnected (rootCarrier base r ∩ interior P0) := by
  letI := trace_contractible (rootCarrierDiskMap base r) (interior P0)
    (root_carrier_model_open_disk_retained base other r hl hs P0 hP0)
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem new1_root_pair_support_subset_literal (j : Fin 14) :
    planeCell (secondCutCell j) ∪ planeCell secondMacroNew1 ⊆
      secondCutUnion := by
  rw [second_cut_union_eq_fourteen_complete_cells]
  intro x hx
  rcases hx with hx | hx
  · exact mem_iUnion.mpr ⟨j,hx⟩
  · exact mem_iUnion.mpr ⟨9,hx⟩

theorem new1_root_pair_support_subset_P0 (j : Fin 14)
    (P0 : Set stablePlane) (hP0 : secondCutUnion ⊆ P0) :
    planeCell (secondCutCell j) ∪ planeCell secondMacroNew1 ⊆ P0 :=
  (new1_root_pair_support_subset_literal j).trans hP0

theorem new1_return_port1_support_subset_P0 (P0 : Set stablePlane)
    (hP0 : secondCutUnion ⊆ P0) : returnPortSupport 1 ⊆ P0 :=
  (return_port_support_subset_literal 1).trans hP0

theorem new1_return21_model_eq_return_port1 :
    wordHomeomorph (word secondMacroNew1) '' returnOverlap 21 0 =
      returnPortCarrier 1 := by
  calc
    wordHomeomorph (word secondMacroNew1) '' returnOverlap 21 0 =
        planeCell secondMacroNew1 ∩ planeCell (secondCutCell 11) :=
      second_new1_old11_whole_return21.symm
    _ = returnPortContact 1 := rfl
    _ = returnPortCarrier 1 := return_port1_whole_contact

theorem secondNew1_pc_family_member_isPathConnected
    (P0 : Set stablePlane) (hP0 : secondCutUnion ⊆ P0) (k : Fin 12)
    (hk : (secondNew1PCFamily P0 k).Nonempty) :
    IsPathConnected (secondNew1PCFamily P0 k) := by
  fin_cases k
  · have hfalse : False := by
      simpa [secondNew1PCFamily, secondNew1OldOpenModel,
        secondNew1OldModel] using hk
    exact hfalse.elim
  · have hfalse : False := by
      simpa [secondNew1PCFamily, secondNew1OldOpenModel,
        secondNew1OldModel] using hk
    exact hfalse.elim
  · change IsPathConnected
      ((wordHomeomorph (word (secondCutCell 3)) ''
        secondBalancedPointCarrier (Coloured.Kernel.carryVector 27)) ∩
        interior P0)
    exact nonempty_subsingleton_isPathConnected _ hk
      (inter_subsingleton_left secondNew1_balanced_model_subsingleton)
  · have hfalse : False := by
      simpa [secondNew1PCFamily, secondNew1OldOpenModel,
        secondNew1OldModel] using hk
    exact hfalse.elim
  · have hfalse : False := by
      simpa [secondNew1PCFamily, secondNew1OldOpenModel,
        secondNew1OldModel] using hk
    exact hfalse.elim
  · have hfalse : False := by
      simpa [secondNew1PCFamily, secondNew1OldOpenModel,
        secondNew1OldModel] using hk
    exact hfalse.elim
  · have hfalse : False := by
      simpa [secondNew1PCFamily, secondNew1OldOpenModel,
        secondNew1OldModel] using hk
    exact hfalse.elim
  · have hfalse : False := by
      simpa [secondNew1PCFamily, secondNew1OldOpenModel,
        secondNew1OldModel] using hk
    exact hfalse.elim
  · change IsPathConnected
      (rootCarrier (secondCutCell 10) 5 ∩ interior P0)
    exact root_carrier_open_isPathConnected (secondCutCell 10)
      secondMacroNew1 5 (by decide) (by decide) P0
      (new1_root_pair_support_subset_P0 10 P0 hP0)
  · change IsPathConnected
      ((wordHomeomorph (word secondMacroNew1) '' returnOverlap 21 0) ∩
        interior P0)
    rw [new1_return21_model_eq_return_port1]
    exact return_open_port_isPathConnected 1 P0
      (new1_return_port1_support_subset_P0 P0 hP0)
  · change IsPathConnected
      ((wordHomeomorph (word secondMacroNew1) '' returnOverlap 36 0) ∩
        interior P0)
    exact nonempty_subsingleton_isPathConnected _ hk
      (inter_subsingleton_left secondNew1_return36_model_subsingleton)
  · change IsPathConnected
      (rootCarrier (secondCutCell 13) 4 ∩ interior P0)
    exact root_carrier_open_isPathConnected (secondCutCell 13)
      secondMacroNew1 4 (by decide) (by decide) P0
      (new1_root_pair_support_subset_P0 13 P0 hP0)

theorem secondNew1_pc_family_member_isPathConnected_or_empty
    (P0 : Set stablePlane) (hP0 : secondCutUnion ⊆ P0) (k : Fin 12) :
    IsPathConnected (secondNew1PCFamily P0 k) ∨
      secondNew1PCFamily P0 k = ∅ := by
  by_cases hk : (secondNew1PCFamily P0 k).Nonempty
  · exact Or.inl (secondNew1_pc_family_member_isPathConnected P0 hP0 k hk)
  · exact Or.inr (not_nonempty_iff_eq_empty.mp hk)

end RauzyN4.R148ActualSecondMacroNew1OpenPortCover

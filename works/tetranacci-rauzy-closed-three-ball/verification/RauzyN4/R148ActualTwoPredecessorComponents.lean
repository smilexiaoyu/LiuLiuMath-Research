import RauzyN4.R148ActualSecondMacroOpenTrace
import Mathlib.Topology.Connected.Clopen

/-! Exact components of the COMPLETE new-pair attachment to old2 UNION old3,
inside the unchanged TEN-cell open region U0. Not the full eight-old union.
A discarded singleton makes two nonempty contractible components; every
circle still fills in its own component. Connectedness is not inferred
from this extension property or from the closed attachment's tie. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148ActualTwoPredecessorComponents
open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization R148ActualFirstMacroTripleWitness
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroOpenAttachment
open R148ActualFirstMacroFourContacts R148ActualSecondMacroOpenTrace
open R148ActualCofinalStoppingCores
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def twoOldAttachment : Set stablePlane :=
  ((planeCell firstMacroNew0 ∪ planeCell firstMacroNew1) ∩
    (planeCell firstMacroOld2 ∪ planeCell firstMacroOld3)) ∩ firstMacroU0

def diagonalClosed : Fin 2 → Set stablePlane :=
  ![planeCell firstMacroNew0 ∩ planeCell firstMacroOld2,
    planeCell firstMacroNew1 ∩ planeCell firstMacroOld3]

def openPiece (i : Fin 2) : Set stablePlane := diagonalClosed i ∩ firstMacroU0

@[simp] theorem openPiece_zero : openPiece 0 = firstRootCut := rfl
@[simp] theorem openPiece_one : openPiece 1 = secondRootCut := rfl

theorem diagonalClosed_isClosed (i : Fin 2) : IsClosed (diagonalClosed i) := by
  fin_cases i <;> exact (whole_planeCell_isCompact _).isClosed.inter
    (whole_planeCell_isCompact _).isClosed

theorem two_old_attachment_eq_union :
    twoOldAttachment = openPiece 0 ∪ openPiece 1 := by
  apply Subset.antisymm
  · rintro x ⟨⟨h0|h1,h2|h3⟩,hu⟩
    · exact Or.inl ⟨⟨h0,h2⟩,hu⟩
    · have hn := first_off_diagonal_open_contacts_empty.1.subset ⟨⟨h0,h3⟩,hu⟩
      exact hn.elim
    · have hn := first_off_diagonal_open_contacts_empty.2.subset ⟨⟨h1,h2⟩,hu⟩
      exact hn.elim
    · exact Or.inr ⟨⟨h1,h3⟩,hu⟩
  · rintro x (⟨⟨h0,h2⟩,hu⟩|⟨⟨h1,h3⟩,hu⟩)
    · exact ⟨⟨Or.inl h0,Or.inl h2⟩,hu⟩
    · exact ⟨⟨Or.inr h1,Or.inr h3⟩,hu⟩

theorem openPiece_disjoint : Disjoint (openPiece 0) (openPiece 1) := by
  apply disjoint_left.mpr
  rintro x ⟨hx0,hu⟩ ⟨hx1,_⟩
  have he := four_cell_intersection_singleton.subset ⟨hx0,hx1⟩
  obtain rfl := mem_singleton_iff.mp he
  exact first_tie_point_not_mem_first_macro_U0 hu

theorem openPiece_subset_attachment (i : Fin 2) : openPiece i ⊆ twoOldAttachment := by
  rw [two_old_attachment_eq_union]
  fin_cases i
  · exact subset_union_left
  · exact subset_union_right

theorem openPiece_contractible (i : Fin 2) : ContractibleSpace ↥(openPiece i) := by
  fin_cases i
  · exact first_root_cut_contractible
  · exact second_root_cut_contractible

theorem openPiece_isPathConnected (i : Fin 2) : IsPathConnected (openPiece i) := by
  letI := openPiece_contractible i
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

def branch (i : Fin 2) : Set ↥twoOldAttachment := Subtype.val ⁻¹' diagonalClosed i

theorem branch_mem_iff (i : Fin 2) (x : ↥twoOldAttachment) :
    x ∈ branch i ↔ (x : stablePlane) ∈ openPiece i :=
  ⟨fun hx => ⟨hx,x.property.2⟩,fun hx => hx.1⟩

def branchHomeomorph (i : Fin 2) : ↥(branch i) ≃ₜ ↥(openPiece i) where
  toFun x := ⟨x.val.val,(branch_mem_iff i x.val).mp x.property⟩
  invFun x := ⟨⟨x.val,openPiece_subset_attachment i x.property⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem branch_closed (i : Fin 2) : IsClosed (branch i) :=
  (diagonalClosed_isClosed i).preimage continuous_subtype_val

theorem branch_disjoint : Disjoint (branch 0) (branch 1) :=
  disjoint_left.mpr (fun x h0 h1 => disjoint_left.mp openPiece_disjoint
    ((branch_mem_iff 0 x).mp h0) ((branch_mem_iff 1 x).mp h1))

theorem branch_cover_pair : branch 0 ∪ branch 1 = univ := by
  ext x
  simp only [mem_union,mem_univ,iff_true]
  have h := two_old_attachment_eq_union.subset x.property
  exact h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

theorem branch_zero_compl : (branch 0)ᶜ = branch 1 := by
  ext x
  have hc : x ∈ branch 0 ∨ x ∈ branch 1 := branch_cover_pair.symm.subset (mem_univ x)
  change (x ∉ branch 0) ↔ x ∈ branch 1
  constructor
  · intro hn
    exact hc.resolve_left hn
  · intro h1 h0
    exact disjoint_left.mp branch_disjoint h0 h1

theorem branch_clopen (i : Fin 2) : IsClopen (branch i) := by
  refine ⟨branch_closed i,?_⟩
  fin_cases i
  · change IsOpen (branch 0)
    rw [←isClosed_compl_iff,branch_zero_compl]
    exact branch_closed 1
  · change IsOpen (branch 1)
    rw [←branch_zero_compl]
    exact (branch_closed 0).isOpen_compl

theorem branch_contractible (i : Fin 2) : ContractibleSpace ↥(branch i) := by
  letI := openPiece_contractible i
  exact (branchHomeomorph i).contractibleSpace

theorem branch_connected (i : Fin 2) : IsConnected (branch i) := by
  letI := branch_contractible i
  exact isConnected_iff_connectedSpace.mpr inferInstance

theorem branches_pairwise : Pairwise (fun i j : Fin 2 => Disjoint (branch i) (branch j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact branch_disjoint
  · exact branch_disjoint.symm
  · exact (hij rfl).elim

theorem branches_cover : (⋃ i : Fin 2, branch i) = univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  have h : x ∈ branch 0 ∨ x ∈ branch 1 := branch_cover_pair.symm.subset (mem_univ x)
  exact h.elim (fun hx => ⟨0,hx⟩) (fun hx => ⟨1,hx⟩)

/-- Exact component classification, on the literal ORIGINAL attachment. -/
def twoOldComponentEquiv : ConnectedComponents ↥twoOldAttachment ≃ Fin 2 :=
  ConnectedComponents.equivOfIsClopenOfIsConnected branch_clopen branches_pairwise
    branches_cover branch_connected

theorem twoOldComponentEquiv_value (i : Fin 2) (x : ↥twoOldAttachment)
    (hx : (x : stablePlane) ∈ openPiece i) :
    twoOldComponentEquiv (ConnectedComponents.mk x) = i :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk branch_clopen branches_pairwise
    branches_cover branch_connected x ((branch_mem_iff i x).mpr hx)

theorem two_old_attachment_not_preconnected : ¬ IsPreconnected twoOldAttachment := by
  intro h
  letI : PreconnectedSpace ↥twoOldAttachment := isPreconnected_iff_preconnectedSpace.mp h
  have he : twoOldComponentEquiv.symm 0 = twoOldComponentEquiv.symm 1 := Subsingleton.elim _ _
  exact (by decide : (0 : Fin 2) ≠ 1) (twoOldComponentEquiv.symm.injective he)

/-- Any actual connected image lies in just one of the two complete traces. -/
theorem connected_map_in_one_piece {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    (f : C(Y,stablePlane)) (hf : range f ⊆ twoOldAttachment) :
    ∃ i : Fin 2, range f ⊆ openPiece i := by
  let g : C(Y,↥twoOldAttachment) := ⟨fun y => ⟨f y,hf ⟨y,rfl⟩⟩,f.continuous.subtype_mk _⟩
  have hc : range g ⊆ branch 0 ∪ branch 1 := by rw [branch_cover_pair]; exact subset_univ _
  rcases (isPreconnected_range g.continuous).subset_or_subset
    (branch_clopen 0).isOpen (branch_clopen 1).isOpen branch_disjoint hc with h|h
  · refine ⟨0,?_⟩
    rintro x ⟨y,rfl⟩
    exact (branch_mem_iff 0 (g y)).mp (h (mem_range_self y))
  · refine ⟨1,?_⟩
    rintro x ⟨y,rfl⟩
    exact (branch_mem_iff 1 (g y)).mp (h (mem_range_self y))

/-- Every loop fills despite disconnectedness of the WHOLE attachment.
The filling stays in the SAME one of the two original components. -/
theorem two_old_componentwise_circle_filling (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ twoOldAttachment) :
    ∃ (i : Fin 2) (F : C(PathDisk.Disk,stablePlane)),
      range f ⊆ openPiece i ∧
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ openPiece i := by
  letI : PreconnectedSpace PathDisk.Sphere :=
    PathDisk.circleParameter.symm.surjective.denseRange.preconnectedSpace
      PathDisk.circleParameter.symm.continuous
  obtain ⟨i,hi⟩ := connected_map_in_one_piece f hf
  have hfill : ∃ F : C(PathDisk.Disk,stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ openPiece i := by
    fin_cases i
    · exact R148DiskTraceContractions.trace_circle_filling firstDiskMap firstMacroU0
        first_model_open_disk_retained f hi
    · exact second_root_cut_circle_filling f hi
  obtain ⟨F,hF,hsub⟩ := hfill
  exact ⟨i,F,hi,hF,hsub⟩

theorem two_old_buffered_circle_filling (f : C(PathDisk.Sphere,stablePlane))
    (hf : range f ⊆ twoOldAttachment) :
    ∃ (i : Fin 2) (F : C(PathDisk.Disk,stablePlane)) (ρ : ℝ), 0 < ρ ∧
      range f ⊆ openPiece i ∧
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ openPiece i ∧ range F ⊆ twoOldAttachment ∧
      Metric.cthickening ρ (range F) ⊆ firstMacroU0 := by
  obtain ⟨i,F,hi,hF,hsub⟩ := two_old_componentwise_circle_filling f hf
  have hU : range F ⊆ firstMacroU0 := fun x hx => (hsub hx).2
  obtain ⟨ρ,hρ,hb⟩ := (isCompact_range F.continuous).exists_cthickening_subset_open
    (show IsOpen firstMacroU0 from isOpen_interior) hU
  exact ⟨i,F,ρ,hρ,hi,hF,hsub,hsub.trans (openPiece_subset_attachment i),hb⟩

end RauzyN4.R148ActualTwoPredecessorComponents

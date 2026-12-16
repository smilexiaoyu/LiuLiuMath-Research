import RauzyN4.R148ActualFourthTraceSeparation

/-! The fifth of the nine disk traces (index 4) is one exact clopen
contractible component of the COMPLETE EIGHT-predecessor attachment.
The other eight traces cannot reconnect it. No exact classification of
the complementary components, good cover or uniform local filling is asserted. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148ActualFullAttachmentDisconnected
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroNineDiskTraces
open R148ActualNineTraceContractions R148ActualFourthTraceTie R148ActualFourthTraceSeparation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

def distinguished : Set ↥firstMacroOpenAttachment := Subtype.val ⁻¹' diskPiece 4
def remainder : Set ↥firstMacroOpenAttachment := Subtype.val ⁻¹' otherClosedPieces

theorem distinguished_mem_iff (x : ↥firstMacroOpenAttachment) :
    x ∈ distinguished ↔ (x:stablePlane) ∈ diskTrace 4 :=
  ⟨fun h => ⟨h,x.property.2⟩,fun h => h.1⟩

theorem remainder_isClosed : IsClosed remainder := by
  have hc : IsClosed otherClosedPieces := by
    unfold otherClosedPieces
    exact isClosed_iUnion_of_finite (fun i =>
      isClosed_iUnion_of_finite (fun _ => (diskPiece_isCompact i).isClosed))
  exact hc.preimage continuous_subtype_val

theorem distinguished_isClosed : IsClosed distinguished :=
  (diskPiece_isCompact 4).isClosed.preimage continuous_subtype_val

theorem distinguished_union_remainder : distinguished ∪ remainder = univ := by
  apply eq_univ_of_forall
  intro x
  have hx := all_eight_old_open_attachment_eq_nine_disk_traces.subset x.property
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  by_cases he : i = 4
  · subst i
    exact Or.inl hi.1
  · exact Or.inr (mem_iUnion₂.mpr ⟨i,he,hi.1⟩)

theorem distinguished_disjoint_remainder : Disjoint distinguished remainder := by
  apply disjoint_left.mpr
  intro x hx hr
  have he := fourth_whole_intersection_with_all_others.subset ⟨hx,hr⟩
  exact fourth_tie_not_mem_same_U0 (mem_singleton_iff.mp he ▸ x.property.2)

theorem distinguished_compl : distinguishedᶜ = remainder := by
  ext x
  constructor
  · intro hx
    exact (distinguished_union_remainder.symm.subset (mem_univ x)).resolve_left hx
  · intro hr hx
    exact disjoint_left.mp distinguished_disjoint_remainder hx hr

theorem distinguished_isClopen : IsClopen distinguished := by
  refine ⟨distinguished_isClosed,?_⟩
  rw [←isClosed_compl_iff,distinguished_compl]
  exact remainder_isClosed

theorem remainder_isClopen : IsClopen remainder := by
  rw [←distinguished_compl]
  exact distinguished_isClopen.compl

/-- No point is lost when the exact component is viewed inside the whole attachment. -/
def distinguishedHomeomorph : ↥distinguished ≃ₜ ↥(diskTrace 4) where
  toFun x := ⟨x.val.val,(distinguished_mem_iff x.val).mp x.property⟩
  invFun x := ⟨⟨x.val,diskTrace_subset_full_attachment 4 x.property⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem distinguishedHomeomorph_value (x : ↥distinguished) :
    (distinguishedHomeomorph x : stablePlane) = (x.val : stablePlane) := rfl

theorem distinguished_contractible : ContractibleSpace ↥distinguished := by
  letI := all_nine_whole_traces_contractible 4
  exact distinguishedHomeomorph.contractibleSpace

theorem distinguished_connected : IsConnected distinguished := by
  letI := distinguished_contractible
  exact isConnected_iff_connectedSpace.mpr inferInstance

theorem component_eq_distinguished (x : ↥firstMacroOpenAttachment)
    (hx : x ∈ distinguished) : connectedComponent x = distinguished :=
  Subset.antisymm (distinguished_isClopen.connectedComponent_subset hx)
    (distinguished_connected.isPreconnected.subset_connectedComponent hx)

theorem distinguished_image : Subtype.val '' distinguished = diskTrace 4 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (distinguished_mem_iff y).mp hy
  · intro hx
    exact ⟨⟨x,diskTrace_subset_full_attachment 4 hx⟩,hx.1,rfl⟩

/-- Literal ambient component equality, for EVERY point of the whole trace. -/
theorem actual_fourth_componentIn (x : stablePlane) (hx : x ∈ diskTrace 4) :
    connectedComponentIn firstMacroOpenAttachment x = diskTrace 4 := by
  rw [connectedComponentIn_eq_image (diskTrace_subset_full_attachment 4 hx),
    component_eq_distinguished _ hx.1,distinguished_image]

theorem no_actual_path_from_fourth (i : Fin 9) (hi : i ≠ 4)
    (x y : stablePlane) (hx : x ∈ diskTrace 4) (hy : y ∈ diskTrace i) :
    ¬ JoinedIn firstMacroOpenAttachment x y := by
  intro h
  have hh : y ∈ connectedComponentIn firstMacroOpenAttachment x :=
    ((isPreconnected_range h.somePath.continuous).subset_connectedComponentIn
      ⟨0,h.somePath.source⟩ (by rintro z ⟨t,rfl⟩; exact h.somePath_mem t))
        ⟨1,h.somePath.target⟩
  rw [actual_fourth_componentIn x hx] at hh
  exact disjoint_left.mp (fourth_trace_disjoint_all_other_traces i hi) hh hy

/-- The actual nine-center surjection has a completely determined fiber. -/
theorem componentRepresentative_eq_four_iff (i : Fin 9) :
    componentRepresentative i = componentRepresentative 4 ↔ i = 4 := by
  constructor
  · intro h
    by_contra hi
    have hh : traceInclusion i (diskTraceCentre i) ∈
        connectedComponent (traceInclusion 4 (diskTraceCentre 4)) :=
      ConnectedComponents.coe_eq_coe'.mp h
    rw [component_eq_distinguished _ (diskTraceCentre 4).property.1] at hh
    exact disjoint_left.mp (fourth_trace_disjoint_all_other_traces i hi)
      ((distinguished_mem_iff _).mp hh) (diskTraceCentre i).property
  · rintro rfl
    rfl

theorem remainder_nonempty : remainder.Nonempty := by
  refine ⟨traceInclusion 0 (diskTraceCentre 0),?_⟩
  exact mem_iUnion₂.mpr ⟨0,by decide,(diskTraceCentre 0).property.1⟩

theorem full_attachment_not_preconnected : ¬ IsPreconnected firstMacroOpenAttachment := by
  intro h
  letI : PreconnectedSpace ↥firstMacroOpenAttachment := isPreconnected_iff_preconnectedSpace.mp h
  have he : componentRepresentative 0 = componentRepresentative 4 := Subsingleton.elim _ _
  exact (by decide : (0 : Fin 9) ≠ 4) ((componentRepresentative_eq_four_iff 0).mp he)

theorem full_attachment_component_bounds :
    2 ≤ Nat.card (ConnectedComponents ↥firstMacroOpenAttachment) ∧
      Nat.card (ConnectedComponents ↥firstMacroOpenAttachment) ≤ 9 := by
  letI := full_attachment_components_finite
  refine ⟨?_,full_attachment_components_card_le_nine⟩
  let f : Fin 2 → ConnectedComponents ↥firstMacroOpenAttachment :=
    ![componentRepresentative 4,componentRepresentative 0]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim ((by decide : (0 : Fin 9) ≠ 4)
        ((componentRepresentative_eq_four_iff 0).mp hij.symm))
    · exact False.elim ((by decide : (0 : Fin 9) ≠ 4)
        ((componentRepresentative_eq_four_iff 0).mp hij))
    · rfl
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf

/-- The isolated component does not become connected to the rest under a
common original affine prefix; this is a whole-space homeomorphism transport. -/
theorem prefixed_full_attachment_not_preconnected (stem : OriginalStopping.Blocks) :
    ¬ IsPreconnected (AffineCylinderInteriors.wordHomeomorph (OriginalStopping.word stem) ''
      firstMacroOpenAttachment) := by
  intro h
  have hi := h.image
    (AffineCylinderInteriors.wordHomeomorph (OriginalStopping.word stem)).symm
    (AffineCylinderInteriors.wordHomeomorph (OriginalStopping.word stem)).symm.continuous.continuousOn
  have he : (AffineCylinderInteriors.wordHomeomorph (OriginalStopping.word stem)).symm ''
      (AffineCylinderInteriors.wordHomeomorph (OriginalStopping.word stem) '' firstMacroOpenAttachment) =
        firstMacroOpenAttachment := by
    rw [image_image]
    simp only [Homeomorph.symm_apply_apply,image_id']
  rw [he] at hi
  exact full_attachment_not_preconnected hi

end RauzyN4.R148ActualFullAttachmentDisconnected

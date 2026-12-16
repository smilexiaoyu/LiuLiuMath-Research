import RauzyN4.R148ActualFiveTraceBridges

/-! Exact components of the WHOLE eight-predecessor open attachment.
Five genuine open bridges connect all eight traces except index four.
The isolated component from EB is unchanged. No simple-connectivity or
contraction of the connected eight-trace remainder is inferred. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualTwoFullAttachmentComponents
open R148ActualFirstMacroNineDiskTraces R148ActualNineTraceContractions
open R148ActualFourthTraceSeparation R148ActualFullAttachmentDisconnected
open R148ActualSeventhCellRegrouping R148ActualRegroupedTraceContraction
open R148ActualFiveTraceBridges
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def remainingTraces : Set stablePlane := ⋃ i : Fin 9, ⋃ (_ : i ≠ 4), diskTrace i

theorem remainingTraces_subset_attachment : remainingTraces ⊆ firstMacroOpenAttachment := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
  exact diskTrace_subset_full_attachment i hi

theorem reduced_in_remaining (j : Fin 7) (hj : j ≠ 4) : reducedTrace j ⊆ remainingTraces := by
  intro x hx
  fin_cases j
  · exact mem_iUnion₂.mpr ⟨0,by decide,hx⟩
  · exact mem_iUnion₂.mpr ⟨1,by decide,hx⟩
  · exact mem_iUnion₂.mpr ⟨2,by decide,hx⟩
  · have h : x ∈ groupTrace := hx
    rw [groupTrace_eq_three_traces] at h
    rcases h with h | h | h
    · exact mem_iUnion₂.mpr ⟨3,by decide,h⟩
    · exact mem_iUnion₂.mpr ⟨6,by decide,h⟩
    · exact mem_iUnion₂.mpr ⟨7,by decide,h⟩
  · exact (hj rfl).elim
  · exact mem_iUnion₂.mpr ⟨5,by decide,hx⟩
  · exact mem_iUnion₂.mpr ⟨8,by decide,hx⟩

theorem remaining_in_reduced (x : stablePlane) (hx : x ∈ remainingTraces) :
    ∃ j : Fin 7, j ≠ 4 ∧ x ∈ reducedTrace j := by
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  fin_cases i
  · exact ⟨0,by decide,hx⟩
  · exact ⟨1,by decide,hx⟩
  · exact ⟨2,by decide,hx⟩
  · exact ⟨3,by decide,member_trace_subset_group 3 (by decide) hx⟩
  · exact (hi rfl).elim
  · exact ⟨5,by decide,hx⟩
  · exact ⟨3,by decide,member_trace_subset_group 6 (by decide) hx⟩
  · exact ⟨3,by decide,member_trace_subset_group 7 (by decide) hx⟩
  · exact ⟨6,by decide,hx⟩

theorem reduced_pathConnected (j : Fin 7) : IsPathConnected (reducedTrace j) := by
  letI := reducedTrace_contractible j
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- The paths use the actual within-member contractions and actual open
bridge points. Only five bridges are needed, not a good-cover theorem. -/
theorem each_remaining_point_to_hub (j : Fin 7) (hj : j ≠ 4)
    (x : stablePlane) (hx : x ∈ reducedTrace j) :
    JoinedIn remainingTraces x (bridgePoint 0) := by
  have step (k : Fin 7) (hk : k ≠ 4) {a b : stablePlane}
      (ha : a ∈ reducedTrace k) (hb : b ∈ reducedTrace k) :
      JoinedIn remainingTraces a b :=
    ((reduced_pathConnected k).joinedIn a ha b hb).mono (reduced_in_remaining k hk)
  have h0 := actual_bridge_memberships 0
  have h1 := actual_bridge_memberships 1
  have h2 := actual_bridge_memberships 2
  have h3 := actual_bridge_memberships 3
  have h4 := actual_bridge_memberships 4
  have from2 (y : stablePlane) (hy : y ∈ reducedTrace 2) :
      JoinedIn remainingTraces y (bridgePoint 0) :=
    (step 2 (by decide) hy h2.2).trans (step 3 (by decide) h2.1 h0.2)
  have from5 (y : stablePlane) (hy : y ∈ reducedTrace 5) :
      JoinedIn remainingTraces y (bridgePoint 0) :=
    (step 5 (by decide) hy h3.2).trans (from2 _ h3.1)
  fin_cases j
  · exact step 0 (by decide) hx h0.1
  · exact (step 1 (by decide) hx h1.1).trans (step 3 (by decide) h1.2 h0.2)
  · exact from2 x hx
  · exact step 3 (by decide) hx h0.2
  · exact (hj rfl).elim
  · exact from5 x hx
  · exact (step 6 (by decide) hx h4.2).trans (from5 _ h4.1)

theorem remainingTraces_isPathConnected : IsPathConnected remainingTraces := by
  refine ⟨bridgePoint 0,reduced_in_remaining 0 (by decide) (actual_bridge_memberships 0).1,?_⟩
  intro x hx
  obtain ⟨j,hj,hxj⟩ := remaining_in_reduced x hx
  exact (each_remaining_point_to_hub j hj x hxj).symm

/-- Literal original ambient complement of the already isolated trace. -/
theorem remainingTraces_eq_sdiff :
    remainingTraces = firstMacroOpenAttachment \ diskTrace 4 := by
  ext x
  constructor
  · intro hx
    refine ⟨remainingTraces_subset_attachment hx,?_⟩
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp hx
    exact fun h4 => disjoint_left.mp (fourth_trace_disjoint_all_other_traces i hi) h4 hm
  · rintro ⟨hx,hn⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (all_eight_old_open_attachment_eq_nine_disk_traces.subset hx)
    have hne : i ≠ 4 := by intro he; subst i; exact hn hi
    exact mem_iUnion₂.mpr ⟨i,hne,hi⟩

theorem remainder_mem_iff (x : ↥firstMacroOpenAttachment) :
    x ∈ remainder ↔ (x:stablePlane) ∈ remainingTraces := by
  constructor
  · intro hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,hi,hm,x.property.2⟩
  · intro hx
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,hi,hm.1⟩

theorem remainder_pathConnected : IsPathConnected remainder := by
  have he : remainder = (Subtype.val ⁻¹' remainingTraces : Set ↥firstMacroOpenAttachment) := by
    ext x
    exact remainder_mem_iff x
  rw [he]
  exact remainingTraces_isPathConnected.preimage_coe remainingTraces_subset_attachment

theorem remainder_connected : IsConnected remainder := remainder_pathConnected.isConnected

theorem component_eq_remainder (x : ↥firstMacroOpenAttachment) (hx : x ∈ remainder) :
    connectedComponent x = remainder :=
  Subset.antisymm (remainder_isClopen.connectedComponent_subset hx)
    (remainder_connected.isPreconnected.subset_connectedComponent hx)

theorem remainder_image : Subtype.val '' remainder = remainingTraces := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (remainder_mem_iff y).mp hy
  · intro hx
    exact ⟨⟨x,remainingTraces_subset_attachment hx⟩,(remainder_mem_iff _).mpr hx,rfl⟩

theorem actual_remaining_componentIn (x : stablePlane) (hx : x ∈ remainingTraces) :
    connectedComponentIn firstMacroOpenAttachment x = remainingTraces := by
  rw [connectedComponentIn_eq_image (remainingTraces_subset_attachment hx),
    component_eq_remainder _ ((remainder_mem_iff _).mpr hx),remainder_image]

def componentBranch : Fin 2 → Set ↥firstMacroOpenAttachment := ![distinguished,remainder]

theorem componentBranch_clopen (i : Fin 2) : IsClopen (componentBranch i) := by
  fin_cases i
  · exact distinguished_isClopen
  · exact remainder_isClopen

theorem componentBranch_connected (i : Fin 2) : IsConnected (componentBranch i) := by
  fin_cases i
  · exact distinguished_connected
  · exact remainder_connected

theorem componentBranch_pairwise :
    Pairwise (fun i j : Fin 2 => Disjoint (componentBranch i) (componentBranch j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact distinguished_disjoint_remainder
  · exact distinguished_disjoint_remainder.symm
  · exact (hij rfl).elim

theorem componentBranch_cover : (⋃ i : Fin 2, componentBranch i) = univ := by
  apply eq_univ_of_forall
  intro x
  rcases distinguished_union_remainder.symm.subset (mem_univ x) with h | h
  · exact mem_iUnion.mpr ⟨0,h⟩
  · exact mem_iUnion.mpr ⟨1,h⟩

/-- Exact classification of the complete eight-predecessor attachment,
not the earlier two-predecessor subattachment. -/
def fullComponentEquiv : ConnectedComponents ↥firstMacroOpenAttachment ≃ Fin 2 :=
  ConnectedComponents.equivOfIsClopenOfIsConnected componentBranch_clopen
    componentBranch_pairwise componentBranch_cover componentBranch_connected

theorem fullComponentEquiv_value (i : Fin 2) (x : ↥firstMacroOpenAttachment)
    (hx : x ∈ componentBranch i) : fullComponentEquiv (ConnectedComponents.mk x) = i :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk componentBranch_clopen
    componentBranch_pairwise componentBranch_cover componentBranch_connected x hx

theorem full_attachment_exactly_two_components :
    Nat.card (ConnectedComponents ↥firstMacroOpenAttachment) = 2 := by
  simpa only [Nat.card_fin] using Nat.card_congr fullComponentEquiv

theorem all_nine_representatives_classified (i : Fin 9) :
    fullComponentEquiv (componentRepresentative i) = if i = 4 then 0 else 1 := by
  by_cases hi : i = 4
  · subst i
    rw [if_pos rfl]
    exact fullComponentEquiv_value 0 _ (diskTraceCentre 4).property.1
  · rw [if_neg hi]
    exact fullComponentEquiv_value 1 _
      ((remainder_mem_iff _).mpr (mem_iUnion₂.mpr ⟨i,hi,(diskTraceCentre i).property⟩))

/-- Every point, not only the nine chosen centers, receives an exact
path-component decision. The forward direction uses an actual path. -/
theorem actual_path_iff_same_component (x y : stablePlane)
    (hx : x ∈ firstMacroOpenAttachment) (hy : y ∈ firstMacroOpenAttachment) :
    JoinedIn firstMacroOpenAttachment x y ↔ (x ∈ diskTrace 4 ↔ y ∈ diskTrace 4) := by
  have forward {a b : stablePlane} (h : JoinedIn firstMacroOpenAttachment a b)
      (ha : a ∈ diskTrace 4) : b ∈ diskTrace 4 := by
    have hb : b ∈ connectedComponentIn firstMacroOpenAttachment a :=
      (isPreconnected_range h.somePath.continuous).subset_connectedComponentIn
        ⟨0,h.somePath.source⟩ (by rintro z ⟨t,rfl⟩; exact h.somePath_mem t)
          ⟨1,h.somePath.target⟩
    rwa [actual_fourth_componentIn a ha] at hb
  constructor
  · intro h
    exact ⟨forward h,forward h.symm⟩
  · intro he
    by_cases hx4 : x ∈ diskTrace 4
    · exact ((diskTrace_isPathConnected 4).joinedIn x hx4 y (he.mp hx4)).mono
        (diskTrace_subset_full_attachment 4)
    · have hy4 : y ∉ diskTrace 4 := fun h => hx4 (he.mpr h)
      exact (remainingTraces_isPathConnected.joinedIn x
        (remainingTraces_eq_sdiff.symm.subset ⟨hx,hx4⟩) y
        (remainingTraces_eq_sdiff.symm.subset ⟨hy,hy4⟩)).mono remainingTraces_subset_attachment

/-- Exact component classification also under every common original prefix.
This transports the entire attachment by its actual ambient homeomorphism. -/
def prefixedFullComponentEquiv (stem : OriginalStopping.Blocks) :
    ConnectedComponents ↥(AffineCylinderInteriors.wordHomeomorph (OriginalStopping.word stem) ''
      firstMacroOpenAttachment) ≃ Fin 2 := by
  let e := (AffineCylinderInteriors.wordHomeomorph (OriginalStopping.word stem)).image
    firstMacroOpenAttachment
  have hf : ∀ y : ↥firstMacroOpenAttachment, IsConnected (e.symm ⁻¹' {y}) := by
    intro y
    have he : e.symm ⁻¹' {y} = {e y} := by
      ext z
      change e.symm z = y ↔ z = e y
      exact ⟨fun h => (e.apply_symm_apply z).symm.trans (congrArg e h),
        fun h => (congrArg e.symm h).trans (e.symm_apply_apply y)⟩
    rw [he]
    exact isConnected_singleton
  exact (e.symm.isQuotientMap.isCoinducing.connectedComponentsHomeomorph hf).toEquiv.trans fullComponentEquiv

theorem all_prefixed_full_attachments_exactly_two_components (stem : OriginalStopping.Blocks) :
    Nat.card (ConnectedComponents ↥(AffineCylinderInteriors.wordHomeomorph
      (OriginalStopping.word stem) '' firstMacroOpenAttachment)) = 2 := by
  simpa only [Nat.card_fin] using Nat.card_congr (prefixedFullComponentEquiv stem)

end RauzyN4.R148ActualTwoFullAttachmentComponents

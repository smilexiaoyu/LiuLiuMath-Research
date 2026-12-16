import RauzyN4.R148ActualTerminalArcRetraction

/-! Two actual successive relative collapses, preserving the entire five-piece
remainder. The inverse of the resulting homotopy equivalence is the literal
original inclusion. No fundamental-group vanishing is asserted. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.R148ActualTwoTraceCollapse
open R148ActualFirstMacroNineDiskTraces R148ActualFirstMacroOpenRetention
open R148ActualFirstTraceInterface R148ActualFirstTraceCollapse
open R148ActualTerminalTraceInterface R148ActualTerminalArcRetraction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def afterTwoClosed : Set stablePlane :=
  ⋃ i : Fin 9, ⋃ (_ : i ≠ 0 ∧ i ≠ 8), diskPiece i

theorem afterTwoClosed_isClosed : IsClosed afterTwoClosed :=
  isClosed_iUnion_of_finite (fun i => isClosed_iUnion_of_finite
    (fun _ => (diskPiece_isCompact i).isClosed))

theorem afterTwo_eq_cut : afterTwoTraces = afterTwoClosed ∩ firstMacroU0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion₂.mpr ⟨i,hi,hx.1⟩,hx.2⟩
  · rintro ⟨hx,hu⟩
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,hi,hx,hu⟩

theorem afterTwo_subset_first : afterTwoTraces ⊆ afterFirstTrace := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i,hi.1,hx⟩

theorem afterTwo_subset_full : afterTwoTraces ⊆ firstMacroOpenAttachment :=
  afterTwo_subset_first.trans afterFirst_subset_full

theorem terminal_subset_first : diskTrace 8 ⊆ afterFirstTrace :=
  fun x hx => mem_iUnion₂.mpr ⟨8,by decide,hx⟩

def terminalPart : Set ↥afterFirstTrace := Subtype.val ⁻¹' diskPiece 8
def remainingPart : Set ↥afterFirstTrace := Subtype.val ⁻¹' afterTwoClosed

theorem terminalPart_closed : IsClosed terminalPart :=
  (diskPiece_isCompact 8).isClosed.preimage continuous_subtype_val

theorem remainingPart_closed : IsClosed remainingPart :=
  afterTwoClosed_isClosed.preimage continuous_subtype_val

theorem remainingPart_mem_iff (x : ↥afterFirstTrace) :
    x ∈ remainingPart ↔ (x:stablePlane) ∈ afterTwoTraces := by
  have hU := (afterFirst_eq_cut.subset x.property).2
  exact ⟨fun h => afterTwo_eq_cut.symm.subset ⟨h,hU⟩,
    fun h => (afterTwo_eq_cut.subset h).1⟩

theorem terminal_remaining_cover : terminalPart ∪ remainingPart = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp x.property
  by_cases he : i = 8
  · subst i
    exact Or.inl hx.1
  · exact Or.inr (mem_iUnion₂.mpr ⟨i,⟨hi,he⟩,hx.1⟩)

def terminalPartHomeomorph : ↥terminalPart ≃ₜ ↥(diskTrace 8) where
  toFun x := ⟨x.val.val,x.property,(afterFirst_eq_cut.subset x.val.property).2⟩
  invFun x := ⟨⟨x.val,terminal_subset_first x.property⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The second relative collapse acts on the unchanged first remainder. -/
theorem exists_second_relative_collapse :
    ∃ f : C(↥afterFirstTrace,↥afterFirstTrace),
      ∃ H : (ContinuousMap.id ↥afterFirstTrace).Homotopy f,
        (∀ x, (f x:stablePlane) ∈ afterTwoTraces) ∧
        (∀ x : ↥afterFirstTrace, (x:stablePlane) ∈ afterTwoTraces →
          ∀ t : unitInterval, H (t,x) = x) := by
  obtain ⟨r,H,hr,hfix⟩ := exists_terminal_trace_seam_fixed_homotopy
  let e := terminalPartHomeomorph
  let rL : C(↥terminalPart,↥terminalPart) :=
    ⟨fun x => e.symm (r (e x)),e.symm.continuous.comp (r.continuous.comp e.continuous)⟩
  let HL : (ContinuousMap.id ↥terminalPart).Homotopy rL := {
    toFun := fun tx => e.symm (H (tx.1,e tx.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun x => (congrArg e.symm (H.map_zero_left (e x))).trans (e.symm_apply_apply x)
    map_one_left := fun x => congrArg e.symm (H.map_one_left (e x)) }
  have hend (x : ↥terminalPart) : (rL x:↥afterFirstTrace) ∈ remainingPart := by
    apply (remainingPart_mem_iff _).mpr
    exact (entire_terminal_interface.symm.subset
      (show (r (e x):stablePlane) ∈ terminalArcTrace from
        ⟨hr (e x),(r (e x)).property.2⟩)).2
  have hfixed (x : ↥terminalPart) (hx : (x:↥afterFirstTrace) ∈ remainingPart)
      (t : unitInterval) : HL (t,x) = x := by
    have hs : (e x:stablePlane) ∈ terminalArc :=
      (entire_terminal_interface.subset ⟨(e x).property,(remainingPart_mem_iff x.val).mp hx⟩).1
    exact (congrArg e.symm (hfix (e x) hs t)).trans (e.symm_apply_apply x)
  obtain ⟨f,K,hendK,hfixK⟩ := closed_leaf_collapse terminalPart remainingPart
    terminalPart_closed remainingPart_closed terminal_remaining_cover rL HL hend hfixed
  exact ⟨f,K,fun x => (remainingPart_mem_iff _).mp (hendK x),
    fun x hx t => hfixK x ((remainingPart_mem_iff x).mpr hx) t⟩

/-- Compose the two actual homotopies, fixing the WHOLE final remainder. -/
theorem exists_full_two_trace_collapse :
    ∃ f : C(↥firstMacroOpenAttachment,↥firstMacroOpenAttachment),
      ∃ H : (ContinuousMap.id ↥firstMacroOpenAttachment).Homotopy f,
        (∀ x, (f x:stablePlane) ∈ afterTwoTraces) ∧
        (∀ x : ↥firstMacroOpenAttachment, (x:stablePlane) ∈ afterTwoTraces →
          ∀ t : unitInterval, H (t,x) = x) := by
  obtain ⟨f1,H1,hf1,hfix1⟩ := exists_actual_full_attachment_collapse
  obtain ⟨f2,H2,hf2,hfix2⟩ := exists_second_relative_collapse
  let r1 : C(↥firstMacroOpenAttachment,↥afterFirstTrace) :=
    ⟨fun x => ⟨(f1 x:stablePlane),hf1 x⟩,
      (continuous_subtype_val.comp f1.continuous).subtype_mk _⟩
  let f : C(↥firstMacroOpenAttachment,↥firstMacroOpenAttachment) :=
    remainderInclusion.comp (f2.comp r1)
  let K : f1.Homotopy f := {
    toFun := fun tx => remainderInclusion (H2 (tx.1,r1 tx.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun x => congrArg remainderInclusion (H2.map_zero_left (r1 x))
    map_one_left := fun x => congrArg remainderInclusion (H2.map_one_left (r1 x)) }
  have hK (x : ↥firstMacroOpenAttachment) (hx : (x:stablePlane) ∈ afterTwoTraces)
      (t : unitInterval) : K (t,x) = x := by
    have he : f1 x = x := (H1.map_one_left x).symm.trans
      (hfix1 x (afterTwo_subset_first hx) 1)
    have hm : (r1 x:stablePlane) ∈ afterTwoTraces := by
      change (f1 x:stablePlane) ∈ afterTwoTraces
      rw [he]
      exact hx
    change remainderInclusion (H2 (t,r1 x)) = x
    rw [hfix2 (r1 x) hm t]
    exact he
  refine ⟨f,H1.trans K,fun x => hf2 (r1 x),?_⟩
  intro x hx t
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hfix1 x (afterTwo_subset_first hx) _
  · exact hK x hx _

def finalInclusion : C(↥afterTwoTraces,↥firstMacroOpenAttachment) :=
  ContinuousMap.inclusion afterTwo_subset_full

/-- The inverse map is not an arbitrary isomorphic replacement: it is the
literal original subspace inclusion at every retained point. -/
theorem exists_full_two_trace_equivalence :
    ∃ e : ↥firstMacroOpenAttachment ≃ₕ ↥afterTwoTraces,
      e.invFun = finalInclusion := by
  obtain ⟨f,H,hf,hfix⟩ := exists_full_two_trace_collapse
  let r : C(↥firstMacroOpenAttachment,↥afterTwoTraces) :=
    ⟨fun x => ⟨(f x:stablePlane),hf x⟩,
      (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  have hc : finalInclusion.comp r = f := by ext x; rfl
  have hr : r.comp finalInclusion = ContinuousMap.id ↥afterTwoTraces := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    have h := (H.map_one_left (finalInclusion x)).symm.trans
      (hfix (finalInclusion x) x.property 1)
    exact congrArg (fun z : ↥firstMacroOpenAttachment => (z:stablePlane)) h
  refine ⟨{toFun := r,invFun := finalInclusion,left_inv := ?_,right_inv := ?_},rfl⟩
  · rw [hc]
    exact ⟨H.symm⟩
  · rw [hr]

theorem actual_two_trace_pi1_inclusion_bijective (b : ↥afterTwoTraces) :
    Function.Bijective (FundamentalGroup.mapOfEq finalInclusion
      (show finalInclusion b = finalInclusion b from rfl)) := by
  obtain ⟨e,he⟩ := exists_full_two_trace_equivalence
  have hv : e.symm b = finalInclusion b :=
    congrArg (fun f : C(↥afterTwoTraces,↥firstMacroOpenAttachment) => f b) he
  have hb := DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.symm b (finalInclusion b) hv
  change Function.Bijective (FundamentalGroup.mapOfEq e.invFun hv) at hb
  simpa only [he] using hb

/-- The untouched set left to analyze is precisely five original pieces. -/
theorem afterTwo_exact_five_piece_union :
    afterTwoTraces = diskTrace 1 ∪ (diskTrace 2 ∪
      (R148ActualSeventhCellRegrouping.groupTrace ∪ (diskTrace 4 ∪ diskTrace 5))) := by
  rw [R148ActualSeventhCellRegrouping.groupTrace_eq_three_traces]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    fin_cases i
    · exact (hi.1 rfl).elim
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inl (Or.inl hx)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hx))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr hx))))
    · exact (hi.2 rfl).elim
  · rintro x (h1|h2|(h3|h6|h7)|h4|h5)
    · exact mem_iUnion₂.mpr ⟨1,by decide,h1⟩
    · exact mem_iUnion₂.mpr ⟨2,by decide,h2⟩
    · exact mem_iUnion₂.mpr ⟨3,by decide,h3⟩
    · exact mem_iUnion₂.mpr ⟨6,by decide,h6⟩
    · exact mem_iUnion₂.mpr ⟨7,by decide,h7⟩
    · exact mem_iUnion₂.mpr ⟨4,by decide,h4⟩
    · exact mem_iUnion₂.mpr ⟨5,by decide,h5⟩

end RauzyN4.R148ActualTwoTraceCollapse

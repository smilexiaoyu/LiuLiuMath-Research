import RauzyN4.R148ActualFifthArcRetraction

/-! Three original trace removals, composed as an actual strong deformation
retraction and fixing the ENTIRE four-piece remainder. The inclusion is the
literal original map. No fundamental group is asserted to vanish. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.R148ActualThreeTraceCollapse
open R148ActualFirstMacroNineDiskTraces R148ActualFirstMacroOpenRetention
open R148ActualFirstTraceCollapse R148ActualTerminalTraceInterface
open R148ActualTwoTraceCollapse R148ActualFifthTraceInterface R148ActualFifthArcRetraction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def afterThreeClosed : Set stablePlane :=
  ⋃ i : Fin 9, ⋃ (_ : i ≠ 0 ∧ i ≠ 8 ∧ i ≠ 5), diskPiece i

theorem afterThreeClosed_isClosed : IsClosed afterThreeClosed :=
  isClosed_iUnion_of_finite (fun i => isClosed_iUnion_of_finite
    (fun _ => (diskPiece_isCompact i).isClosed))

theorem afterThree_eq_cut : afterThreeTraces = afterThreeClosed ∩ firstMacroU0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion₂.mpr ⟨i,hi,hx.1⟩,hx.2⟩
  · rintro ⟨hx,hu⟩
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,hi,hx,hu⟩

theorem afterThree_subset_two : afterThreeTraces ⊆ afterTwoTraces := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i,⟨hi.1,hi.2.1⟩,hx⟩

theorem afterThree_subset_full : afterThreeTraces ⊆ firstMacroOpenAttachment :=
  afterThree_subset_two.trans afterTwo_subset_full

theorem fifth_subset_two : diskTrace 5 ⊆ afterTwoTraces :=
  fun x hx => mem_iUnion₂.mpr ⟨5,by decide,hx⟩

def fifthPart : Set ↥afterTwoTraces := Subtype.val ⁻¹' diskPiece 5
def finalPart : Set ↥afterTwoTraces := Subtype.val ⁻¹' afterThreeClosed

theorem fifthPart_closed : IsClosed fifthPart :=
  (diskPiece_isCompact 5).isClosed.preimage continuous_subtype_val

theorem finalPart_closed : IsClosed finalPart :=
  afterThreeClosed_isClosed.preimage continuous_subtype_val

theorem finalPart_mem_iff (x : ↥afterTwoTraces) :
    x ∈ finalPart ↔ (x:stablePlane) ∈ afterThreeTraces := by
  have hU := (afterTwo_eq_cut.subset x.property).2
  exact ⟨fun h => afterThree_eq_cut.symm.subset ⟨h,hU⟩,
    fun h => (afterThree_eq_cut.subset h).1⟩

theorem fifth_final_cover : fifthPart ∪ finalPart = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp x.property
  by_cases he : i = 5
  · subst i
    exact Or.inl hx.1
  · exact Or.inr (mem_iUnion₂.mpr ⟨i,⟨hi.1,hi.2,he⟩,hx.1⟩)

def fifthPartHomeomorph : ↥fifthPart ≃ₜ ↥(diskTrace 5) where
  toFun x := ⟨x.val.val,x.property,(afterTwo_eq_cut.subset x.val.property).2⟩
  invFun x := ⟨⟨x.val,fifth_subset_two x.property⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The newly constructed collapse on the whole post-EF space. -/
theorem exists_third_relative_collapse :
    ∃ f : C(↥afterTwoTraces,↥afterTwoTraces),
      ∃ H : (ContinuousMap.id ↥afterTwoTraces).Homotopy f,
        (∀ x, (f x:stablePlane) ∈ afterThreeTraces) ∧
        (∀ x : ↥afterTwoTraces, (x:stablePlane) ∈ afterThreeTraces →
          ∀ t : unitInterval, H (t,x) = x) := by
  obtain ⟨r,H,hr,hfix⟩ := exists_fifth_trace_seam_fixed_homotopy
  let e := fifthPartHomeomorph
  let rL : C(↥fifthPart,↥fifthPart) :=
    ⟨fun x => e.symm (r (e x)),e.symm.continuous.comp (r.continuous.comp e.continuous)⟩
  let HL : (ContinuousMap.id ↥fifthPart).Homotopy rL := {
    toFun := fun tx => e.symm (H (tx.1,e tx.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun x => (congrArg e.symm (H.map_zero_left (e x))).trans (e.symm_apply_apply x)
    map_one_left := fun x => congrArg e.symm (H.map_one_left (e x)) }
  have hend (x : ↥fifthPart) : (rL x:↥afterTwoTraces) ∈ finalPart := by
    apply (finalPart_mem_iff _).mpr
    exact (entire_fifth_interface.symm.subset
      (show (r (e x):stablePlane) ∈ fifthArcTrace from
        ⟨hr (e x),(r (e x)).property.2⟩)).2
  have hfixed (x : ↥fifthPart) (hx : (x:↥afterTwoTraces) ∈ finalPart)
      (t : unitInterval) : HL (t,x) = x := by
    have hs : (e x:stablePlane) ∈ fifthArc :=
      (entire_fifth_interface.subset ⟨(e x).property,(finalPart_mem_iff x.val).mp hx⟩).1
    exact (congrArg e.symm (hfix (e x) hs t)).trans (e.symm_apply_apply x)
  obtain ⟨f,K,hendK,hfixK⟩ := closed_leaf_collapse fifthPart finalPart
    fifthPart_closed finalPart_closed fifth_final_cover rL HL hend hfixed
  exact ⟨f,K,fun x => (finalPart_mem_iff _).mp (hendK x),
    fun x hx t => hfixK x ((finalPart_mem_iff x).mpr hx) t⟩

/-- Actual time concatenation with the two accepted EF removals. Every
point of the whole final subspace is fixed for every time. -/
theorem exists_full_three_trace_collapse :
    ∃ f : C(↥firstMacroOpenAttachment,↥firstMacroOpenAttachment),
      ∃ H : (ContinuousMap.id ↥firstMacroOpenAttachment).Homotopy f,
        (∀ x, (f x:stablePlane) ∈ afterThreeTraces) ∧
        (∀ x : ↥firstMacroOpenAttachment, (x:stablePlane) ∈ afterThreeTraces →
          ∀ t : unitInterval, H (t,x) = x) := by
  obtain ⟨f1,H1,hf1,hfix1⟩ := exists_full_two_trace_collapse
  obtain ⟨f2,H2,hf2,hfix2⟩ := exists_third_relative_collapse
  let r1 : C(↥firstMacroOpenAttachment,↥afterTwoTraces) :=
    ⟨fun x => ⟨(f1 x:stablePlane),hf1 x⟩,
      (continuous_subtype_val.comp f1.continuous).subtype_mk _⟩
  let f : C(↥firstMacroOpenAttachment,↥firstMacroOpenAttachment) :=
    finalInclusion.comp (f2.comp r1)
  let K : f1.Homotopy f := {
    toFun := fun tx => finalInclusion (H2 (tx.1,r1 tx.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun x => congrArg finalInclusion (H2.map_zero_left (r1 x))
    map_one_left := fun x => congrArg finalInclusion (H2.map_one_left (r1 x)) }
  have hK (x : ↥firstMacroOpenAttachment) (hx : (x:stablePlane) ∈ afterThreeTraces)
      (t : unitInterval) : K (t,x) = x := by
    have he : f1 x = x := (H1.map_one_left x).symm.trans
      (hfix1 x (afterThree_subset_two hx) 1)
    have hm : (r1 x:stablePlane) ∈ afterThreeTraces := by
      change (f1 x:stablePlane) ∈ afterThreeTraces
      rw [he]
      exact hx
    change finalInclusion (H2 (t,r1 x)) = x
    rw [hfix2 (r1 x) hm t]
    exact he
  refine ⟨f,H1.trans K,fun x => hf2 (r1 x),?_⟩
  intro x hx t
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hfix1 x (afterThree_subset_two hx) _
  · exact hK x hx _

def threeInclusion : C(↥afterThreeTraces,↥firstMacroOpenAttachment) :=
  ContinuousMap.inclusion afterThree_subset_full

theorem exists_full_three_trace_equivalence :
    ∃ e : ↥firstMacroOpenAttachment ≃ₕ ↥afterThreeTraces,
      e.invFun = threeInclusion := by
  obtain ⟨f,H,hf,hfix⟩ := exists_full_three_trace_collapse
  let r : C(↥firstMacroOpenAttachment,↥afterThreeTraces) :=
    ⟨fun x => ⟨(f x:stablePlane),hf x⟩,
      (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  have hc : threeInclusion.comp r = f := by ext x; rfl
  have hr : r.comp threeInclusion = ContinuousMap.id ↥afterThreeTraces := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    have h := (H.map_one_left (threeInclusion x)).symm.trans
      (hfix (threeInclusion x) x.property 1)
    exact congrArg (fun z : ↥firstMacroOpenAttachment => (z:stablePlane)) h
  refine ⟨{toFun := r,invFun := threeInclusion,left_inv := ?_,right_inv := ?_},rfl⟩
  · rw [hc]
    exact ⟨H.symm⟩
  · rw [hr]

theorem actual_three_trace_pi1_inclusion_bijective (b : ↥afterThreeTraces) :
    Function.Bijective (FundamentalGroup.mapOfEq threeInclusion
      (show threeInclusion b = threeInclusion b from rfl)) := by
  obtain ⟨e,he⟩ := exists_full_three_trace_equivalence
  have hv : e.symm b = threeInclusion b :=
    congrArg (fun f : C(↥afterThreeTraces,↥firstMacroOpenAttachment) => f b) he
  have hb := DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.symm b (threeInclusion b) hv
  change Function.Bijective (FundamentalGroup.mapOfEq e.invFun hv) at hb
  simpa only [he] using hb

/-- The isolated component is untouched. Only THREE interacting pieces
remain. Shared seams are retained; this is not a set difference. -/
theorem afterThree_exact_four_piece_union :
    afterThreeTraces = diskTrace 1 ∪ (diskTrace 2 ∪
      (R148ActualSeventhCellRegrouping.groupTrace ∪ diskTrace 4)) := by
  rw [R148ActualSeventhCellRegrouping.groupTrace_eq_three_traces]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    fin_cases i
    · exact (hi.1 rfl).elim
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inl (Or.inl hx)))
    · exact Or.inr (Or.inr (Or.inr hx))
    · exact (hi.2.2 rfl).elim
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl hx))))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr hx))))
    · exact (hi.2.1 rfl).elim
  · rintro x (h1|h2|(h3|h6|h7)|h4)
    · exact mem_iUnion₂.mpr ⟨1,by decide,h1⟩
    · exact mem_iUnion₂.mpr ⟨2,by decide,h2⟩
    · exact mem_iUnion₂.mpr ⟨3,by decide,h3⟩
    · exact mem_iUnion₂.mpr ⟨6,by decide,h6⟩
    · exact mem_iUnion₂.mpr ⟨7,by decide,h7⟩
    · exact mem_iUnion₂.mpr ⟨4,by decide,h4⟩

end RauzyN4.R148ActualThreeTraceCollapse

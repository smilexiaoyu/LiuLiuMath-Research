import RauzyN4.R148ActualFirstTraceRetraction
import RauzyN4.FiniteClosedPasting
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv

/-! Collapse a whole actual trace, fixing every point of the complete
remainder. The closed-cover pasting is on time times the original union;
it never replaces the union by a nerve or assumes a collar. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.R148ActualFirstTraceCollapse
open R148ActualFirstMacroNineDiskTraces R148ActualFirstMacroOpenRetention
open R148ActualFirstTraceInterface R148ActualFirstTraceRetraction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- Generic two-closed-set pasting, with an actual seam-fixed homotopy. -/
theorem closed_leaf_collapse {X : Type} [TopologicalSpace X]
    (L R : Set X) (hL : IsClosed L) (hR : IsClosed R) (hc : L ∪ R = univ)
    (r : C(↥L,↥L)) (H : (ContinuousMap.id ↥L).Homotopy r)
    (hend : ∀ x : ↥L, (r x : X) ∈ R)
    (hfix : ∀ x : ↥L, (x:X) ∈ R → ∀ t : unitInterval, H (t,x) = x) :
    ∃ f : C(X,X), ∃ K : (ContinuousMap.id X).Homotopy f,
      (∀ x, f x ∈ R) ∧ (∀ x ∈ R, ∀ t : unitInterval, K (t,x) = x) := by
  let P : Bool → Set (unitInterval × X) := fun b =>
    if b then Prod.snd ⁻¹' R else Prod.snd ⁻¹' L
  have hP (b : Bool) : IsClosed (P b) := by
    cases b
    · exact hL.preimage continuous_snd
    · exact hR.preimage continuous_snd
  have hcover : (⋃ b : Bool, P b) = univ := by
    apply eq_univ_of_forall
    intro tx
    rcases hc.symm.subset (mem_univ tx.2) with h | h
    · exact mem_iUnion.mpr ⟨false,h⟩
    · exact mem_iUnion.mpr ⟨true,h⟩
  let g : ∀ b : Bool, C(↥(P b),X) := fun b =>
    match b with
    | false => ⟨fun tx => (H (tx.val.1,⟨tx.val.2,tx.property⟩) : X),by fun_prop⟩
    | true => ⟨fun tx => tx.val.2,by fun_prop⟩
  have agree : ∀ b c tx (hb : tx ∈ P b) (hc : tx ∈ P c),
      g b ⟨tx,hb⟩ = g c ⟨tx,hc⟩ := by
    intro b c tx hb hc
    cases b <;> cases c
    · rfl
    · exact congrArg (fun z : ↥L => (z:X)) (hfix ⟨tx.2,hb⟩ hc tx.1)
    · exact (congrArg (fun z : ↥L => (z:X)) (hfix ⟨tx.2,hc⟩ hb tx.1)).symm
    · rfl
  let G : C(unitInterval × X,X) := ClosedPasting.paste P hP hcover g agree
  have left (t : unitInterval) (x : ↥L) : G (t,x.val) = (H (t,x) : X) :=
    ClosedPasting.paste_on P hP hcover g agree false ⟨(t,x.val),x.property⟩
  have right (t : unitInterval) (x : X) (hx : x ∈ R) : G (t,x) = x :=
    ClosedPasting.paste_on P hP hcover g agree true ⟨(t,x),hx⟩
  let f : C(X,X) := G.comp ⟨fun x => (1,x),by fun_prop⟩
  have zero (x : X) : G (0,x) = x := by
    rcases hc.symm.subset (mem_univ x) with hx | hx
    · exact (left 0 ⟨x,hx⟩).trans (congrArg (fun z : ↥L => (z:X)) (H.map_zero_left ⟨x,hx⟩))
    · exact right 0 x hx
  let K : (ContinuousMap.id X).Homotopy f := {
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := zero
    map_one_left := fun _ => rfl }
  refine ⟨f,K,?_,fun x hx t => right t x hx⟩
  intro x
  rcases hc.symm.subset (mem_univ x) with hx | hx
  · change G (1,x) ∈ R
    rw [left 1 ⟨x,hx⟩]
    have hz : H (1,⟨x,hx⟩) = r ⟨x,hx⟩ := H.map_one_left _
    rw [hz]
    exact hend ⟨x,hx⟩
  · change G (1,x) ∈ R
    rw [right 1 x hx]
    exact hx

def afterClosed : Set stablePlane := ⋃ i : Fin 9, ⋃ (_ : i ≠ 0), diskPiece i

theorem afterClosed_isClosed : IsClosed afterClosed :=
  isClosed_iUnion_of_finite (fun i => isClosed_iUnion_of_finite (fun _ => (diskPiece_isCompact i).isClosed))

theorem afterFirst_eq_cut : afterFirstTrace = afterClosed ∩ firstMacroU0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion₂.mpr ⟨i,hi,hx.1⟩,hx.2⟩
  · rintro ⟨hx,hu⟩
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,hi,hx,hu⟩

theorem afterFirst_subset_full : afterFirstTrace ⊆ firstMacroOpenAttachment := by
  intro x hx
  obtain ⟨i,_,hx⟩ := mem_iUnion₂.mp hx
  exact R148ActualNineTraceContractions.diskTrace_subset_full_attachment i hx

def leafPart : Set ↥firstMacroOpenAttachment := Subtype.val ⁻¹' diskPiece 0
def restPart : Set ↥firstMacroOpenAttachment := Subtype.val ⁻¹' afterClosed

theorem leafPart_closed : IsClosed leafPart := (diskPiece_isCompact 0).isClosed.preimage continuous_subtype_val
theorem restPart_closed : IsClosed restPart := afterClosed_isClosed.preimage continuous_subtype_val

theorem restPart_mem_iff (x : ↥firstMacroOpenAttachment) :
    x ∈ restPart ↔ (x:stablePlane) ∈ afterFirstTrace :=
  ⟨fun h => afterFirst_eq_cut.symm.subset ⟨h,x.property.2⟩,
    fun h => (afterFirst_eq_cut.subset h).1⟩

theorem parts_cover : leafPart ∪ restPart = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,hi⟩ := mem_iUnion.mp (all_eight_old_open_attachment_eq_nine_disk_traces.subset x.property)
  by_cases h : i = 0
  · subst i
    exact Or.inl hi.1
  · exact Or.inr (mem_iUnion₂.mpr ⟨i,h,hi.1⟩)

def leafHomeomorph : ↥leafPart ≃ₜ ↥(diskTrace 0) where
  toFun x := ⟨x.val.val,x.property,x.val.property.2⟩
  invFun x := ⟨⟨x.val,R148ActualNineTraceContractions.diskTrace_subset_full_attachment 0 x.property⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The whole original attachment retracts strongly onto its whole remainder.
No loop, radius, collar or unknown glue certificate is supplied. -/
theorem exists_actual_full_attachment_collapse :
    ∃ f : C(↥firstMacroOpenAttachment,↥firstMacroOpenAttachment),
      ∃ H : (ContinuousMap.id ↥firstMacroOpenAttachment).Homotopy f,
        (∀ x, (f x:stablePlane) ∈ afterFirstTrace) ∧
        (∀ x : ↥firstMacroOpenAttachment, (x:stablePlane) ∈ afterFirstTrace →
          ∀ t : unitInterval, H (t,x) = x) := by
  obtain ⟨r,H,hr,hfix⟩ := exists_first_trace_seam_fixed_homotopy
  let e := leafHomeomorph
  let rL : C(↥leafPart,↥leafPart) :=
    ⟨fun x => e.symm (r (e x)),e.symm.continuous.comp (r.continuous.comp e.continuous)⟩
  let HL : (ContinuousMap.id ↥leafPart).Homotopy rL := {
    toFun := fun tx => e.symm (H (tx.1,e tx.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun x => (congrArg e.symm (H.map_zero_left (e x))).trans (e.symm_apply_apply x)
    map_one_left := fun x => congrArg e.symm (H.map_one_left (e x)) }
  have hend (x : ↥leafPart) : (rL x : ↥firstMacroOpenAttachment) ∈ restPart := by
    apply (restPart_mem_iff _).mpr
    have h := first_trace_entire_attachment.symm.subset
      (show (r (e x):stablePlane) ∈ firstArcTrace from ⟨hr (e x),(r (e x)).property.2⟩)
    exact h.2
  have hfixed (x : ↥leafPart) (hx : (x : ↥firstMacroOpenAttachment) ∈ restPart)
      (t : unitInterval) : HL (t,x) = x := by
    have hs : e x ∈ seam :=
      (first_trace_entire_attachment.subset ⟨(e x).property,(restPart_mem_iff x.val).mp hx⟩).1
    exact (congrArg e.symm (hfix (e x) hs t)).trans (e.symm_apply_apply x)
  obtain ⟨f,K,hendK,hfixK⟩ := closed_leaf_collapse leafPart restPart
    leafPart_closed restPart_closed parts_cover rL HL hend hfixed
  exact ⟨f,K,fun x => (restPart_mem_iff _).mp (hendK x),
    fun x hx t => hfixK x ((restPart_mem_iff x).mpr hx) t⟩

def remainderInclusion : C(↥afterFirstTrace,↥firstMacroOpenAttachment) :=
  ContinuousMap.inclusion afterFirst_subset_full

/-- Homotopy equivalence with the LITERAL original inclusion as its inverse. -/
theorem exists_actual_remainder_equivalence :
    ∃ e : ↥firstMacroOpenAttachment ≃ₕ ↥afterFirstTrace,
      e.invFun = remainderInclusion := by
  obtain ⟨f,H,hf,hfix⟩ := exists_actual_full_attachment_collapse
  let r : C(↥firstMacroOpenAttachment,↥afterFirstTrace) :=
    ⟨fun x => ⟨(f x:stablePlane),hf x⟩,
      (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  have hcomp : remainderInclusion.comp r = f := by ext x; rfl
  have hr : r.comp remainderInclusion = ContinuousMap.id ↥afterFirstTrace := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    have h := (H.map_one_left (remainderInclusion x)).symm.trans
      (hfix (remainderInclusion x) x.property 1)
    exact congrArg (fun z : ↥firstMacroOpenAttachment => (z:stablePlane)) h
  refine ⟨{toFun := r,invFun := remainderInclusion,left_inv := ?_,right_inv := ?_},rfl⟩
  · rw [hcomp]
    exact ⟨H.symm⟩
  · rw [hr]

/-- Every remaining original basepoint has the SAME inclusion-induced group
isomorphism. This does not assert either fundamental group is trivial. -/
theorem actual_remainder_pi1_inclusion_bijective (b : ↥afterFirstTrace) :
    Function.Bijective (FundamentalGroup.mapOfEq remainderInclusion
      (show remainderInclusion b = remainderInclusion b from rfl)) := by
  obtain ⟨e,he⟩ := exists_actual_remainder_equivalence
  have hv : e.symm b = remainderInclusion b :=
    congrArg (fun f : C(↥afterFirstTrace,↥firstMacroOpenAttachment) => f b) he
  have hb := DifferentialGeometry.Topology.fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.symm b (remainderInclusion b) hv
  change Function.Bijective (FundamentalGroup.mapOfEq e.invFun hv) at hb
  simpa only [he] using hb

end RauzyN4.R148ActualFirstTraceCollapse

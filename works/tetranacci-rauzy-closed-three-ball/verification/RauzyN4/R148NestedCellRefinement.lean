import RauzyN4.R148NestedCellIsolation
import RauzyN4.R148JordanRefinementTree
import Mathlib.Data.List.Pairwise

/-! A prescribed strict inner Cell is one literal leaf of a three-leaf
original refinement. The two remaining closed leaves exhaust exactly the
parent minus the chosen open inner region. These are actual geometric
sets, not three labels imposed on an unknown partition. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148NestedCellRefinement
open R148FiniteJordanProtection R148ProtectedJordanSubdivision R148ClosedSplitGeometry
open R148NestedCellIsolation R148JordanRefinementTree
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

/-- The original D record occurs literally. No merely homeomorphic or
geometrically close surrogate for its complete set is used. -/
theorem exists_three_leaf_isolation (P D : Cell) (hDP : D.closed ⊆ P.inside) :
    ∃ (T : Refinement P) (E F : Cell),
      T.leaves = [D,E,F] ∧ E.closed ∪ F.closed = P.closed \ D.inside := by
  obtain ⟨S,R,hD,hR,hcircle⟩ := isolate_nested_cell P D hDP
  let T : Refinement P := .node S (.node R (.leaf R.left) (.leaf R.right)) (.leaf S.right)
  have hleaves : T.leaves = [D,R.right,S.right] := by simp only [T,Refinement.leaves,hD,List.cons_append,List.nil_append]
  have hDE : Disjoint D.inside R.right.inside := by simpa only [hD] using R.child_disjoint
  have hDL : D.inside ⊆ S.left.inside := by simpa only [hD] using R.left_in
  have hDF : Disjoint D.inside S.right.inside := S.child_disjoint.mono_left hDL
  have hEC : R.right.closed ⊆ P.closed := (closure_mono R.right_in).trans (closure_mono S.left_in)
  have hFC : S.right.closed ⊆ P.closed := closure_mono S.right_in
  have hboundary : range D.circle ⊆ R.right.closed ∪ S.right.closed := by
    intro z hz
    rcases hcircle.symm.subset hz with hfirst | hsecond
    · exact Or.inr ((S.closure_meet.symm.subset hfirst.1).2)
    · exact Or.inl ((R.closure_meet.symm.subset hsecond).2)
  refine ⟨T,R.right,S.right,hleaves,Subset.antisymm ?_ ?_⟩
  · intro z hz
    rcases hz with he|hf
    · exact ⟨hEC he,fun hd => disjoint_left.mp (open_disjoint_closed D R.right hDE) hd he⟩
    · exact ⟨hFC hf,fun hd => disjoint_left.mp (open_disjoint_closed D S.right hDF) hd hf⟩
  · rintro z ⟨hz,hzD⟩
    obtain ⟨A,hA,hzA⟩ := (T.closed_cover z).mp hz
    have hmem : A = D ∨ A = R.right ∨ A = S.right := by simpa [hleaves] using hA
    rcases hmem with he|he|he
    · rw [he] at hzA
      rcases (closure_eq_self_union_frontier (s := D.inside)).subset hzA with hi|hf
      · exact False.elim (hzD hi)
      · exact hboundary (D.inside_frontier ▸ hf)
    · exact Or.inl (he ▸ hzA)
    · exact Or.inr (he ▸ hzA)

/-- No other closed leaf can meet the OPEN interior of the isolated leaf.
The conclusion deliberately includes whole closed neighboring leaves. -/
theorem leaf_unique_at_inside {P : Cell} (T : Refinement P)
    {D E : Cell} (hD : D ∈ T.leaves) (hE : E ∈ T.leaves)
    {x : BoundarySpace} (hxD : x ∈ D.inside) (hxE : x ∈ E.closed) : E = D := by
  by_contra hne
  letI : Std.Symm (fun A B : Cell => Disjoint A.inside B.inside) :=
    ⟨fun _ _ h => h.symm⟩
  have hd : Disjoint D.inside E.inside := T.leaves_pairwise.forall hD hE (Ne.symm hne)
  exact disjoint_left.mp (open_disjoint_closed D E hd) hxD hxE

/-- The converse to the already proved graft-leaf origin theorem. -/
theorem leaf_mem_graft {P : Cell} (T : Refinement P) (f : ∀ E : Cell, Refinement E)
    {E D : Cell} (hE : E ∈ T.leaves) (hD : D ∈ (f E).leaves) :
    D ∈ (T.graft f).leaves := by
  induction T with
  | leaf P =>
    have he : E = P := List.mem_singleton.mp hE
    subst E
    exact hD
  | node S L R ihL ihR =>
    rcases List.mem_append.mp hE with hl|hr
    · exact List.mem_append.mpr (Or.inl (ihL hl))
    · exact List.mem_append.mpr (Or.inr (ihR hr))

theorem graft_length_le_three {P : Cell} (T : Refinement P)
    (f : ∀ E : Cell, Refinement E) (hf : ∀ E, (f E).leaves.length ≤ 3) :
    (T.graft f).leaves.length ≤ 3 * T.leaves.length := by
  induction T with
  | leaf P => simpa only [Refinement.graft,Refinement.leaves,List.length_singleton,mul_one] using hf P
  | node S L R ihL ihR =>
    simp only [Refinement.graft,Refinement.leaves,List.length_append] at *
    omega

/-- Isolate D inside a specified CURRENT leaf, without drawing unrelated
cuts or erasing any point of the old skeleton. All new leaves remain in
old complete leaves by the already proved graft containment theorem. -/
theorem isolate_inside_current_leaf {P : Cell} (T : Refinement P)
    (E D : Cell) (hE : E ∈ T.leaves) (hDE : D.closed ⊆ E.inside) :
    ∃ U : Refinement P, Refinement.Extends T U ∧ D ∈ U.leaves ∧
      U.leaves.length ≤ 3 * T.leaves.length := by
  classical
  obtain ⟨V,A,B,hV,_⟩ := exists_three_leaf_isolation E D hDE
  let f : ∀ F : Cell, Refinement F := fun F =>
    if h : F = E then h.symm ▸ V else .leaf F
  have hfE : f E = V := by simp only [f,dif_pos rfl]
  have hf (F : Cell) : (f F).leaves.length ≤ 3 := by
    by_cases h : F = E
    · subst F
      simp only [hfE,hV,List.length_cons,List.length_nil]
      omega
    · simp only [f,dif_neg h,Refinement.leaves,List.length_singleton]
      omega
  refine ⟨T.graft f,T.graft_extends f,leaf_mem_graft T f hE ?_,graft_length_le_three T f hf⟩
  rw [hfE,hV]
  exact List.mem_cons_self

end RauzyN4.R148NestedCellRefinement

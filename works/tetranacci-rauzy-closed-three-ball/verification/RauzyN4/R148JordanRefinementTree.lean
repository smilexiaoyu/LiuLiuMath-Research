import RauzyN4.R148ClosedPairSubdivision

/-! Finite actual binary crosscut trees. Each leaf is a proved original
Jordan Cell, not an intersection atom of unrelated cuts. Every old cut is
retained under grafting; closed leaves cover the whole closed parent. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148JordanRefinementTree
open R148FiniteJordanProtection R148ProtectedJordanSubdivision R148ClosedSplitGeometry
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

inductive Refinement : Cell → Type
  | leaf (P : Cell) : Refinement P
  | node {P : Cell} (S : BinarySplit P) (L : Refinement S.left)
      (R : Refinement S.right) : Refinement P

namespace Refinement

def leaves {P : Cell} : Refinement P → List Cell
  | .leaf P => [P]
  | .node _ L R => leaves L ++ leaves R

def seams {P : Cell} : Refinement P → Set BoundarySpace
  | .leaf P => range P.circle
  | .node S L R => range S.cut ∪ (seams L ∪ seams R)

theorem leaf_inside_subset {P : Cell} (T : Refinement P)
    {D : Cell} (hD : D ∈ T.leaves) : D.inside ⊆ P.inside := by
  induction T with
  | leaf P =>
    have he : D = P := List.mem_singleton.mp hD
    subst D
    exact Subset.rfl
  | node S L R ihL ihR =>
    rcases List.mem_append.mp hD with hl|hr
    · exact (ihL hl).trans S.left_in
    · exact (ihR hr).trans S.right_in

theorem leaf_closed_subset {P : Cell} (T : Refinement P)
    {D : Cell} (hD : D ∈ T.leaves) : D.closed ⊆ P.closed :=
  closure_mono (T.leaf_inside_subset hD)

theorem closed_cover {P : Cell} (T : Refinement P) (z : BoundarySpace) :
    z ∈ P.closed ↔ ∃ D ∈ T.leaves, z ∈ D.closed := by
  induction T with
  | leaf P => simp only [leaves,List.mem_singleton,exists_eq_left]
  | node S L R ihL ihR =>
    rw [←S.closure_union]
    change (z ∈ S.left.closed ∨ z ∈ S.right.closed) ↔ _
    rw [ihL,ihR]
    simp only [leaves,List.mem_append,or_and_right,exists_or]

theorem leaves_pairwise {P : Cell} (T : Refinement P) :
    T.leaves.Pairwise (fun D E => Disjoint D.inside E.inside) := by
  induction T with
  | leaf P => simp [leaves]
  | node S L R ihL ihR =>
    apply List.pairwise_append.mpr
    exact ⟨ihL,ihR,fun D hd E he => S.child_disjoint.mono
      (L.leaf_inside_subset hd) (R.leaf_inside_subset he)⟩

theorem circle_subset_seams {P : Cell} (T : Refinement P) : range P.circle ⊆ T.seams := by
  induction T with
  | leaf P => exact Subset.rfl
  | node S L R ihL ihR =>
    intro z hz
    rcases S.circle_union.symm.subset (Or.inl hz) with hL|hR
    · exact Or.inr (Or.inl (ihL hL))
    · exact Or.inr (Or.inr (ihR hR))

theorem seams_subset_closed {P : Cell} (T : Refinement P) : T.seams ⊆ P.closed := by
  induction T with
  | leaf P => exact R148CellBridges.circle_subset_closed P
  | node S L R ihL ihR =>
    exact union_subset S.carrier_in (union_subset
      (ihL.trans (closure_mono S.left_in)) (ihR.trans (closure_mono S.right_in)))

theorem seams_isCompact {P : Cell} (T : Refinement P) : IsCompact T.seams := by
  induction T with
  | leaf P => exact isCompact_range P.circle.continuous
  | node S L R ihL ihR => exact (isCompact_range S.cut.continuous).union (ihL.union ihR)

theorem leaf_circle_subset {P : Cell} (T : Refinement P)
    {D : Cell} (hD : D ∈ T.leaves) : range D.circle ⊆ T.seams := by
  induction T with
  | leaf P =>
    have he : D = P := List.mem_singleton.mp hD
    subst D
    exact Subset.rfl
  | node S L R ihL ihR =>
    rcases List.mem_append.mp hD with hl|hr
    · exact (ihL hl).trans (subset_union_left.trans subset_union_right)
    · exact (ihR hr).trans (subset_union_right.trans subset_union_right)

theorem leaf_inside_disjoint_seams {P : Cell} (T : Refinement P)
    {D : Cell} (hD : D ∈ T.leaves) : Disjoint D.inside T.seams := by
  induction T with
  | leaf P =>
    have he : D = P := List.mem_singleton.mp hD
    subst D
    exact (R148CellBridges.circle_not_inside P).symm
  | node S L R ihL ihR =>
    apply disjoint_left.mpr
    intro z hz hs
    rcases List.mem_append.mp hD with hl|hr
    · have hzL := L.leaf_inside_subset hl hz
      rcases hs with hcut | hls | hrs
      · exact (S.residual.symm.subset (Or.inl hzL)).2 hcut
      · exact disjoint_left.mp (ihL hl) hz hls
      · exact disjoint_left.mp (open_disjoint_closed S.left S.right S.child_disjoint)
          hzL (R.seams_subset_closed hrs)
    · have hzR := R.leaf_inside_subset hr hz
      rcases hs with hcut | hls | hrs
      · exact (S.residual.symm.subset (Or.inr hzR)).2 hcut
      · exact disjoint_left.mp (open_disjoint_closed S.right S.left S.child_disjoint.symm)
          hzR (L.seams_subset_closed hls)
      · exact disjoint_left.mp (ihR hr) hz hrs

/-- There is no residual region missing from the actual finite decomposition. -/
theorem residual_cover {P : Cell} (T : Refinement P) (z : BoundarySpace) :
    z ∈ P.closed \ T.seams ↔ ∃ D ∈ T.leaves, z ∈ D.inside := by
  constructor
  · rintro ⟨hz,hzs⟩
    obtain ⟨D,hd,hzD⟩ := (T.closed_cover z).mp hz
    rcases (closure_eq_self_union_frontier (s := D.inside)).subset hzD with hi|hf
    · exact ⟨D,hd,hi⟩
    · exact False.elim (hzs (T.leaf_circle_subset hd (D.inside_frontier ▸ hf)))
  · rintro ⟨D,hd,hz⟩
    exact ⟨T.leaf_closed_subset hd (subset_closure hz),fun hs =>
      disjoint_left.mp (T.leaf_inside_disjoint_seams hd) hz hs⟩

def graft {P : Cell} (T : Refinement P) (f : ∀ D : Cell, Refinement D) : Refinement P :=
  match T with
  | .leaf P => f P
  | .node S L R => .node S (graft L f) (graft R f)

theorem graft_leaf_origin {P : Cell} (T : Refinement P) (f : ∀ D : Cell, Refinement D)
    {D : Cell} (hD : D ∈ (T.graft f).leaves) :
    ∃ E ∈ T.leaves, D ∈ (f E).leaves := by
  induction T with
  | leaf P => exact ⟨P,by simp [leaves],hD⟩
  | node S L R ihL ihR =>
    rcases List.mem_append.mp hD with hl|hr
    · obtain ⟨E,he,hde⟩ := ihL hl
      exact ⟨E,List.mem_append.mpr (Or.inl he),hde⟩
    · obtain ⟨E,he,hde⟩ := ihR hr
      exact ⟨E,List.mem_append.mpr (Or.inr he),hde⟩

/-- Grafting keeps all previous seam points, not just the original boundary. -/
theorem seams_subset_graft {P : Cell} (T : Refinement P) (f : ∀ D : Cell, Refinement D) :
    T.seams ⊆ (T.graft f).seams := by
  induction T with
  | leaf P => exact (f P).circle_subset_seams
  | node S L R ihL ihR => exact union_subset_union Subset.rfl (union_subset_union ihL ihR)

/-- A new tree retains the old seam and refines each old whole closed leaf. -/
def Extends {P : Cell} (T U : Refinement P) : Prop :=
  T.seams ⊆ U.seams ∧ ∀ D ∈ U.leaves, ∃ E ∈ T.leaves, D.closed ⊆ E.closed

theorem extends_refl {P : Cell} (T : Refinement P) : Extends T T :=
  ⟨Subset.rfl,fun D hd => ⟨D,hd,Subset.rfl⟩⟩

theorem extends_trans {P : Cell} {T U V : Refinement P}
    (hTU : Extends T U) (hUV : Extends U V) : Extends T V := by
  refine ⟨hTU.1.trans hUV.1,?_⟩
  intro D hd
  obtain ⟨E,he,hDE⟩ := hUV.2 D hd
  obtain ⟨F,hf,hEF⟩ := hTU.2 E he
  exact ⟨F,hf,hDE.trans hEF⟩

theorem graft_extends {P : Cell} (T : Refinement P) (f : ∀ D : Cell, Refinement D) :
    Extends T (T.graft f) := by
  refine ⟨T.seams_subset_graft f,?_⟩
  intro D hd
  obtain ⟨E,he,hDE⟩ := T.graft_leaf_origin f hd
  exact ⟨E,he,(f E).leaf_closed_subset hDE⟩

end Refinement
end RauzyN4.R148JordanRefinementTree

import RauzyN4.FrozenTerminalForestGoal
import RauzyN4.ActualCoreComponents

/-! Construction of a complete finite actual compression forest.

Well-founded recursion constructs the derivation from one connected actual
core. A nonterminal node produces an essential proper disk internally. Both
actual three-dimensional children are recursively exhausted in the separating
case. Intrinsic cost additivity bounds the TOTAL number of nodes, including
both branches, rather than only the depth of a chosen branch.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualTerminalForest

open TerminalForestGoal EssentialDiskGoal InteriorCompressionGoal
open ActualBoundaryComplexityGoal ExteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

@[simp] theorem forestComplexity_nil : forestComplexity ([] : List (CorePiece (E := E))) = 0 := rfl

@[simp] theorem forestComplexity_cons (P : CorePiece (E := E)) (L : List (CorePiece (E := E))) :
    forestComplexity (P :: L) = pieceComplexity P + forestComplexity L := by
  simp only [forestComplexity, List.map_cons, List.sum_cons]

@[simp] theorem forestComplexity_append (L R : List (CorePiece (E := E))) :
    forestComplexity (L ++ R) = forestComplexity L + forestComplexity R := by
  simp only [forestComplexity, List.map_append, List.sum_append]

/-- A nonterminal actual core supplies its own proper essential disk. -/
theorem exists_essential_cut_of_not_boundaryInjective
    (hdim : Module.finrank ℝ E = 3) (P : CorePiece (E := E))
    (hnot : ¬ BoundaryInjective P) : Nonempty (EssentialCut P) := by
  unfold BoundaryInjective at hnot
  push_neg at hnot
  obtain ⟨c, x, hnot⟩ := hnot
  obtain ⟨D, r, hr, hDN, hproper, hboundary, hnon, d, hsep, hnsep, hasep, hansep⟩ :=
    EssentialDiskBridge.actual_essential_compression_of_noninjective
      P.complex P.manifold P.connected hdim c x hnot
      Set.univ isOpen_univ (subset_univ _)
  exact ⟨{
    disk := D
    param := r
    param_homeomorph := hr
    disk_in_core := hDN
    proper := hproper
    boundary_component := c
    boundary_in_component := hboundary
    essential := hnon
    data := d }⟩

theorem essential_cut_complexity_strict
    (hdim : Module.finrank ℝ E = 3) {P : CorePiece (E := E)} (w : EssentialCut P) :
    letI : Finite w.data.cut.faces := w.data.finite_faces.to_subtype
    boundaryComplexity w.data.cut < pieceComplexity P := by
  exact ActualBoundaryComplexity.actual_boundary_complexity_strict
    P.complex P.manifold hdim w.disk Set.univ w.param w.data
    w.boundary_component w.boundary_in_component w.essential

theorem connected_child_complexity_strict
    (hdim : Module.finrank ℝ E = 3) {P : CorePiece (E := E)}
    (w : EssentialCut P) (hconn : IsConnected w.data.cut.space) :
    pieceComplexity (cutPiece w hconn) < pieceComplexity P :=
  essential_cut_complexity_strict hdim w

/-- The sum of BOTH actual children's boundary costs is the cost of the
whole actual cut. Thus both branches together consume less than the parent. -/
theorem separating_children_complexity_strict
    (hdim : Module.finrank ℝ E = 3) {P : CorePiece (E := E)} (w : EssentialCut P)
    (c₀ c₁ : ConnectedComponents w.data.cut.space) (hne : c₀ ≠ c₁)
    (hall : ∀ c : ConnectedComponents w.data.cut.space, c = c₀ ∨ c = c₁) :
    pieceComplexity (componentPiece w c₀) + pieceComplexity (componentPiece w c₁) <
      pieceComplexity P := by
  letI : Finite w.data.cut.faces := w.data.finite_faces.to_subtype
  letI : Finite (connectedComponentComplex w.data.cut c₀).faces :=
    (connectedComponentComplex_faces_finite w.data.cut c₀).to_subtype
  letI : Finite (connectedComponentComplex w.data.cut c₁).faces :=
    (connectedComponentComplex_faces_finite w.data.cut c₁).to_subtype
  have hsum := ActualCoreComponents.boundaryComplexity_eq_add_of_two_components
    w.data.cut c₀ c₁ hne hall
  have hlt := essential_cut_complexity_strict hdim w
  change boundaryComplexity (connectedComponentComplex w.data.cut c₀) +
    boundaryComplexity (connectedComponentComplex w.data.cut c₁) < pieceComplexity P
  rw [← hsum]
  exact hlt

/-- Every recorded leaf is terminal for its own actual boundary inclusions. -/
theorem tree_all_terminal {P : CorePiece (E := E)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} (t : CompressionTree P n leaves) :
    ∀ Q ∈ leaves, BoundaryInjective Q := by
  induction t with
  | terminal P h =>
    intro Q hQ
    obtain rfl := List.mem_singleton.mp hQ
    exact h
  | nonseparating w hconn child ih => exact ih
  | separating w c₀ c₁ hne h₀ h₁ hall left right ihleft ihright =>
    intro Q hQ
    rcases List.mem_append.mp hQ with hQ | hQ
    · exact ihleft Q hQ
    · exact ihright Q hQ

private theorem append_ne_nil_of_left {α : Type} {L R : List α} (h : L ≠ []) :
    L ++ R ≠ [] := by
  cases L with
  | nil => exact (h rfl).elim
  | cons a L =>
    intro heq
    cases heq

/-- No tree loses all components. -/
theorem tree_leaves_nonempty {P : CorePiece (E := E)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} (t : CompressionTree P n leaves) : leaves ≠ [] := by
  induction t with
  | terminal P h => simp
  | nonseparating w hconn child ih => exact ih
  | separating w c₀ c₁ hne h₀ h₁ hall left right ihleft ihright =>
    exact append_ne_nil_of_left ihleft

/-- Every retained leaf remains a literal subset of the original root. -/
theorem tree_leaf_subset_root {P : CorePiece (E := E)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} (t : CompressionTree P n leaves) :
    ∀ Q ∈ leaves, Q.complex.space ⊆ P.complex.space := by
  induction t with
  | terminal P h =>
    intro Q hQ
    obtain rfl := List.mem_singleton.mp hQ
    exact subset_rfl
  | nonseparating w hconn child ih =>
    intro Q hQ
    exact (ih Q hQ).trans w.data.cut_in_core
  | separating w c₀ c₁ hne h₀ h₁ hall left right ihleft ihright =>
    intro Q hQ
    rcases List.mem_append.mp hQ with hQ | hQ
    · exact (ihleft Q hQ).trans
        ((ActualCutComponentPair.component_subset_cut w.data c₀).trans w.data.cut_in_core)
    · exact (ihright Q hQ).trans
        ((ActualCutComponentPair.component_subset_cut w.data c₁).trans w.data.cut_in_core)

/-- This bounds the total number of actual cuts in both branches of the
entire tree, with every terminal boundary component's cost still counted. -/
theorem tree_steps_add_final_complexity_le
    (hdim : Module.finrank ℝ E = 3) {P : CorePiece (E := E)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} (t : CompressionTree P n leaves) :
    n + forestComplexity leaves ≤ pieceComplexity P := by
  induction t with
  | terminal P h => simp
  | nonseparating w hconn child ih =>
    have hlt := connected_child_complexity_strict hdim w hconn
    omega
  | separating w c₀ c₁ hne h₀ h₁ hall left right ihleft ihright =>
    have hlt := separating_children_complexity_strict hdim w c₀ c₁ hne hall
    rw [forestComplexity_append]
    omega

/-- Well-founded recursion constructs an actual terminating derivation.
Both subtrees are recursively built after a separating cut. -/
theorem exists_compression_tree
    (hdim : Module.finrank ℝ E = 3) (P : CorePiece (E := E)) :
    ∃ (n : ℕ) (leaves : List (CorePiece (E := E))), CompressionTree P n leaves := by
  refine (measure (pieceComplexity (E := E))).wf.induction
    (C := fun Q => ∃ (n : ℕ) (leaves : List (CorePiece (E := E))), CompressionTree Q n leaves)
    P ?_
  intro P ih
  by_cases hterminal : BoundaryInjective P
  · exact ⟨0, [P], CompressionTree.terminal P hterminal⟩
  · obtain ⟨w⟩ := exists_essential_cut_of_not_boundaryInjective hdim P hterminal
    letI : Finite w.data.cut.faces := w.data.finite_faces.to_subtype
    obtain ⟨c₀, c₁, h₀, h₁, hall⟩ :=
      ActualCutComponentPair.exists_actual_end_components P.connected w.data
    by_cases heq : c₀ = c₁
    · have hcover := ActualCutComponentPair.cut_eq_union_of_actual_caps
        P.connected w.data c₀ c₁ h₀ h₁
      rw [heq, union_self] at hcover
      have hconn : IsConnected w.data.cut.space := by
        rw [hcover]
        exact isConnected_connectedComponentComplex_space w.data.cut c₁
      obtain ⟨n, leaves, child⟩ := ih (cutPiece w hconn)
        (connected_child_complexity_strict hdim w hconn)
      exact ⟨n + 1, leaves, CompressionTree.nonseparating w hconn child⟩
    · have hsum := separating_children_complexity_strict hdim w c₀ c₁ heq hall
      have hleft : pieceComplexity (componentPiece w c₀) < pieceComplexity P := by omega
      have hright : pieceComplexity (componentPiece w c₁) < pieceComplexity P := by omega
      obtain ⟨n₀, leftLeaves, left⟩ := ih (componentPiece w c₀) hleft
      obtain ⟨n₁, rightLeaves, right⟩ := ih (componentPiece w c₁) hright
      exact ⟨n₀ + n₁ + 1, leftLeaves ++ rightLeaves,
        CompressionTree.separating w c₀ c₁ heq h₀ h₁ hall left right⟩

/-- A complete terminal forest is produced, with no supplied finite trace,
no supplied sequence of compressions, and no presumed terminal depth. -/
theorem exists_terminal_forest
    (hdim : Module.finrank ℝ E = 3) (P : CorePiece (E := E)) :
    ∃ (n : ℕ) (leaves : List (CorePiece (E := E))),
      CompressionTree P n leaves ∧ leaves ≠ [] ∧
      (∀ Q ∈ leaves, BoundaryInjective Q) ∧
      (∀ Q ∈ leaves, Q.complex.space ⊆ P.complex.space) ∧
      n + forestComplexity leaves ≤ pieceComplexity P := by
  obtain ⟨n, leaves, t⟩ := exists_compression_tree hdim P
  exact ⟨n, leaves, t, tree_leaves_nonempty t, tree_all_terminal t,
    tree_leaf_subset_root t, tree_steps_add_final_complexity_le hdim t⟩

theorem original_frozen_goal : FrozenTerminalForestGoal (E := E) := by
  intro hdim P
  exact exists_terminal_forest hdim P

end RauzyN4.ActualTerminalForest

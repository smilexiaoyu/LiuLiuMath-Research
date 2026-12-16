import RauzyN4.ActualTerminalForest

/-! All terminal leaf carriers of an actual compression tree are disjoint.
Both separating subtrees remain inside their distinct literal cut components.
This adds consequences of the existing tree without changing its definition
or any frozen target. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ForestLeafDisjointness

open TerminalForestGoal ActualTerminalForest
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Every pair of distinct positions in the leaf list has disjoint actual
carriers. The two sides of every separating node are both retained. -/
theorem tree_leaves_pairwise_disjoint {P : CorePiece (E := E)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} (t : CompressionTree P n leaves) :
    leaves.Pairwise (fun Q R => Disjoint Q.complex.space R.complex.space) := by
  induction t with
  | terminal P h => simp
  | nonseparating w hconn child ih => exact ih
  | separating w c₀ c₁ hne h₀ h₁ hall left right ihleft ihright =>
    apply List.pairwise_append.mpr
    refine ⟨ihleft, ihright, ?_⟩
    intro Q hQ R hR
    exact (pairwise_disjoint_connectedComponentComplex_space w.data.cut hne).mono
      (tree_leaf_subset_root left Q hQ) (tree_leaf_subset_root right R hR)

/-- Every actual leaf is nonempty, so carrier disjointness rules out repeated
pieces in the complete terminal list. -/
theorem tree_leaves_nodup {P : CorePiece (E := E)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} (t : CompressionTree P n leaves) :
    leaves.Nodup := by
  apply (tree_leaves_pairwise_disjoint t).imp
  intro Q R hdis heq
  subst R
  obtain ⟨x, hx⟩ := Q.connected.nonempty
  exact disjoint_left.mp hdis hx hx

/-- A tree with n actual cuts has at most n+1 terminal leaves. Unary
connected cuts preserve leaf count; separating cuts keep both lists. -/
theorem tree_leaves_length_le_steps_add_one {P : CorePiece (E := E)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} (t : CompressionTree P n leaves) :
    leaves.length ≤ n + 1 := by
  induction t with
  | terminal P h => simp
  | nonseparating w hconn child ih => omega
  | separating w c₀ c₁ hne h₀ h₁ hall left right ihleft ihright =>
    rw [List.length_append]
    omega

/-- The original intrinsic boundary complexity bounds the size of the
entire disjoint terminal family as well as the total number of cuts. -/
theorem tree_leaves_length_le_initial_complexity_add_one
    (hdim : Module.finrank ℝ E = 3) {P : CorePiece (E := E)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} (t : CompressionTree P n leaves) :
    leaves.length ≤ pieceComplexity P + 1 := by
  have hlen := tree_leaves_length_le_steps_add_one t
  have hcost := tree_steps_add_final_complexity_le hdim t
  omega

end RauzyN4.ForestLeafDisjointness

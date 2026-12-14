import Mathlib

/-!
# The finite vertical difference-color complex

Authors: Chunqing Liu, Chuyu Liu.

This file certifies explicit rational cochains in the four-vertex, seven-edge
graph extracted in the written argument.  It does not define the actual tiling
hull or its Cech cohomology.  The geometric factor and the topological
identification are separate statements in the written proof.

Every computation below is checked by the Lean kernel; no native decision
procedure or additional axiom is used.
-/

namespace Pisot79.VerticalClasses

abbrev Vertex := Fin 4
abbrev Edge := Fin 7
abbrev VertexCochain := Vertex → ℚ
abbrev EdgeCochain := Edge → ℚ

def D : Matrix Vertex Edge ℚ :=
  ![![-1, 0, 0, 1, 1, 1, 1],
    ![1, 0, -1, 0, 0, -1, -1],
    ![0, -1, 1, 0, 0, 0, 0],
    ![0, 1, 0, -1, -1, 0, 0]]

def F₀ : Matrix Vertex Vertex ℚ :=
  ![![1, 0, 1, 0], ![0, 0, 0, 1],
    ![0, 0, 0, 0], ![0, 1, 0, 0]]

def F₁ : Matrix Edge Edge ℚ :=
  ![![1, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0]]

def coboundary (p : VertexCochain) : EdgeCochain :=
  ![-p 0 + p 1, -p 2 + p 3, -p 1 + p 2,
    p 0 - p 3, p 0 - p 3, p 0 - p 1, p 0 - p 1]

def pullback (c : EdgeCochain) : EdgeCochain :=
  ![c 0 + c 1 + c 2, c 0, c 3, c 5, c 6, c 4, c 3]

def boundary (c : EdgeCochain) : VertexCochain :=
  ![-c 0 + c 3 + c 4 + c 5 + c 6,
    c 0 - c 2 - c 5 - c 6,
    -c 1 + c 2, c 1 - c 3 - c 4]

def pairing (c z : EdgeCochain) : ℚ := ∑ e : Edge, c e * z e

def u : EdgeCochain := ![0, 0, 0, -1, 1, 1, 0]
def v : EdgeCochain := ![0, 0, 0, 0, -1, 1, -1]
def potential : VertexCochain := ![1, 1, 0, 0]
def cycleP : EdgeCochain := ![0, 0, 0, -1, 1, 0, 0]
def cycleQ : EdgeCochain := ![0, 0, 0, 0, 0, -1, 1]

theorem chain_map : D * F₁ = F₀ * D := by
  ext i j
  change (∑ k : Edge, D i k * F₁ k j) = ∑ k : Vertex, F₀ i k * D k j
  fin_cases i <;> fin_cases j <;>
    norm_num [D, F₀, F₁, Matrix.mul_apply, Fin.sum_univ_succ]

theorem coboundary_is_transpose (p : VertexCochain) :
    coboundary p = D.transpose.mulVec p := by
  ext e
  fin_cases e <;>
    simp [coboundary, D, Matrix.transpose, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

theorem pullback_is_transpose (c : EdgeCochain) :
    pullback c = F₁.transpose.mulVec c := by
  ext e
  fin_cases e <;>
    simp [pullback, F₁, Matrix.transpose, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, add_assoc]

theorem boundary_is_matrix (c : EdgeCochain) :
    boundary c = D.mulVec c := by
  ext e
  fin_cases e <;>
    simp [boundary, D, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem cycleP_closed : boundary cycleP = 0 := by
  ext e
  fin_cases e <;> norm_num [boundary, cycleP]

theorem cycleQ_closed : boundary cycleQ = 0 := by
  ext e
  fin_cases e <;> norm_num [boundary, cycleQ]

theorem pullback_u_minus_v : pullback u - v = coboundary potential := by
  ext e
  fin_cases e <;> norm_num [pullback, u, v, coboundary, potential]

theorem pullback_v : pullback v = -u := by
  ext e
  fin_cases e <;> norm_num [pullback, u, v]

theorem pair_u_P : pairing u cycleP = 2 := by
  norm_num [pairing, u, cycleP, Fin.sum_univ_succ]

theorem pair_u_Q : pairing u cycleQ = -1 := by
  norm_num [pairing, u, cycleQ, Fin.sum_univ_succ]

theorem pair_v_P : pairing v cycleP = -1 := by
  norm_num [pairing, v, cycleP, Fin.sum_univ_succ]

theorem pair_v_Q : pairing v cycleQ = -2 := by
  norm_num [pairing, v, cycleQ, Fin.sum_univ_succ]

theorem pairing_determinant :
    pairing u cycleP * pairing v cycleQ -
      pairing u cycleQ * pairing v cycleP = -5 := by
  rw [pair_u_P, pair_u_Q, pair_v_P, pair_v_Q]
  norm_num

theorem coboundary_pair_P (p : VertexCochain) :
    pairing (coboundary p) cycleP = 0 := by
  simp [pairing, coboundary, cycleP, Fin.sum_univ_succ]

theorem coboundary_pair_Q (p : VertexCochain) :
    pairing (coboundary p) cycleQ = 0 := by
  simp [pairing, coboundary, cycleQ, Fin.sum_univ_succ]

/-- The two cochains are linearly independent modulo actual rational
    coboundaries in this finite graph. -/
theorem independent_mod_coboundaries (r s : ℚ) (p : VertexCochain)
    (h : r • u + s • v = coboundary p) : r = 0 ∧ s = 0 := by
  have hp := congrArg (fun c => pairing c cycleP) h
  have hq := congrArg (fun c => pairing c cycleQ) h
  rw [coboundary_pair_P] at hp
  rw [coboundary_pair_Q] at hq
  norm_num [pairing, u, v, cycleP, cycleQ, Fin.sum_univ_succ] at hp hq
  constructor <;> linarith

theorem pullback_pair_P (c : EdgeCochain) :
    pairing (pullback c) cycleP = pairing c cycleQ := by
  simp [pairing, pullback, cycleP, cycleQ, Fin.sum_univ_succ]

theorem pullback_pair_Q (c : EdgeCochain) :
    pairing (pullback c) cycleQ = -pairing c cycleP := by
  simp [pairing, pullback, cycleP, cycleQ, Fin.sum_univ_succ]

def HasNonzeroPair (c : EdgeCochain) : Prop :=
  pairing c cycleP ≠ 0 ∨ pairing c cycleQ ≠ 0

theorem pullback_preserves_nonzero_pair {c : EdgeCochain}
    (hc : HasNonzeroPair c) : HasNonzeroPair (pullback c) := by
  rcases hc with hp | hq
  · right
    rw [pullback_pair_Q]
    exact neg_ne_zero.mpr hp
  · left
    rwa [pullback_pair_P]

def iterPullback : ℕ → EdgeCochain → EdgeCochain
  | 0, c => c
  | n+1, c => pullback (iterPullback n c)

theorem iter_preserves_nonzero_pair {c : EdgeCochain}
    (hc : HasNonzeroPair c) (n : ℕ) : HasNonzeroPair (iterPullback n c) := by
  induction n with
  | zero => exact hc
  | succ n ih => exact pullback_preserves_nonzero_pair ih

theorem nonzero_pair_not_coboundary {c : EdgeCochain}
    (hc : HasNonzeroPair c) : ¬ ∃ p : VertexCochain, c = coboundary p := by
  rintro ⟨p, rfl⟩
  rcases hc with hp | hq
  · exact hp (coboundary_pair_P p)
  · exact hq (coboundary_pair_Q p)

/-- No iterate of the first extra class is a coboundary. This is the exact
    finite-complex assertion required for survival in a sequential direct limit. -/
theorem u_survives_all_iterations (n : ℕ) :
    ¬ ∃ p : VertexCochain, iterPullback n u = coboundary p := by
  apply nonzero_pair_not_coboundary
  apply iter_preserves_nonzero_pair
  left
  rw [pair_u_P]
  norm_num

/-- No iterate of the second extra class is a coboundary. -/
theorem v_survives_all_iterations (n : ℕ) :
    ¬ ∃ p : VertexCochain, iterPullback n v = coboundary p := by
  apply nonzero_pair_not_coboundary
  apply iter_preserves_nonzero_pair
  left
  rw [pair_v_P]
  norm_num

def cycleBasis : Matrix Edge (Fin 4) ℚ :=
  ![![1, 1, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 0],
    ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

def homologyAction : Matrix (Fin 4) (Fin 4) ℚ :=
  ![![1, 1, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]]

theorem cycle_basis_closed : D * cycleBasis = 0 := by
  ext i j
  change (∑ k : Edge, D i k * cycleBasis k j) = 0
  fin_cases i <;> fin_cases j <;>
    norm_num [D, cycleBasis, Matrix.mul_apply, Fin.sum_univ_succ]

theorem cycle_basis_action : F₁ * cycleBasis = cycleBasis * homologyAction := by
  ext i j
  change (∑ k : Edge, F₁ i k * cycleBasis k j) =
    ∑ k : Fin 4, cycleBasis i k * homologyAction k j
  fin_cases i <;> fin_cases j <;>
    norm_num [F₁, cycleBasis, homologyAction, Matrix.mul_apply, Fin.sum_univ_succ]

theorem homology_action_det : homologyAction.det = -1 := by
  decide +kernel

#print axioms chain_map
#print axioms independent_mod_coboundaries
#print axioms u_survives_all_iterations
#print axioms v_survives_all_iterations
#print axioms cycle_basis_action
#print axioms homology_action_det

end Pisot79.VerticalClasses

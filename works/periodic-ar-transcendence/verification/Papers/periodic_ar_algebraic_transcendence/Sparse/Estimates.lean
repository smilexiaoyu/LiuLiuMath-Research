/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Sparse.Alignment
public import Papers.periodic_ar_algebraic_transcendence.Sparse.Density

/-!
# Uniform counting, gap and endpoint estimates

The sum through any fixed ancestor is bounded by the inflated length
carried by mismatches in that prefix. The gap estimate compares the
common prefix with the shift, using the same letter ratio at every depth.
-/

namespace Papers.periodic_ar_algebraic_transcendence.Sparse

public section

open SymbolicDynamics.Substitution

open Filter Finset

variable {A : Type*} [DecidableEq A] {a : A} {tail : List A} {N C : ℕ}
  {w : ℕ → Pair A} {u : ℕ → A} {f : ℕ → ℕ}

/-- Beginning of the interval attached to the j-th mismatch in the enumeration. -/
@[expose] noncomputable def lo (a : A) (tail : List A) (N : ℕ) (u : ℕ → A)
    (w : ℕ → Pair A) (f : ℕ → ℕ) (n j : ℕ) :=
  firstDiff u (displacement a tail N n) (boundary (a :: tail) w n (f j))

/-- End of the interval attached to the j-th mismatch in the enumeration. -/
@[expose] def hi (p : List A) (w : ℕ → Pair A) (f : ℕ → ℕ) (n j : ℕ) :=
  lastPos p w n (f j)

theorem Aligned.gaps (h : Aligned a tail N u w) (hf : StrictMono f)
    (hm : ∀ j, IsMismatch (w (f j))) (n : ℕ) :
    width (a :: tail) n [a] ≤ lo a tail N u w f n 0 ∧
    ∀ j, hi (a :: tail) w f n j + width (a :: tail) n [a] ≤ lo a tail N u w f n (j + 1) := by
  refine ⟨(Nat.le_add_left _ _).trans (h.first_bounds n (hm 0)).1, ?_⟩
  intro j
  have hb : f j + 1 ≤ f (j + 1) := hf (Nat.lt_succ_self _)
  have he := (boundary_strict h.irr (a :: tail) n).monotone hb
  exact (Nat.add_le_add_right ((Nat.sub_le _ 1).trans he) _).trans
    (h.first_bounds n (hm (j + 1))).1

theorem Aligned.length_bound (h : Aligned a tail N u w)
    (hm : ∀ j, IsMismatch (w (f j))) (n j : ℕ) :
    hi (a :: tail) w f n j - lo a tail N u w f n j + 1 ≤
      width (a :: tail) (n + 1) (w (f j)).1 := by
  have hb := (h.first_bounds n (hm j)).1
  have hp := width_pos (a :: tail) (n + 1) (hm j).1.1.1
  rw [hi, lastPos, boundary_step, lo]
  omega

private theorem loss_succ {k : ℕ} (hk : IsMismatch (w k)) (p : List A) (n : ℕ) :
    loss p n (initial w (k + 1)) = loss p n (initial w k) + width p n (w k).1 := by
  have hne : (w k).1.length ≠ 1 :=
    fun he ↦ hk.2 (isCoincidence_iff_isBalancedPair_length_one.mpr ⟨hk.1.1, he⟩)
  rw [initial_succ, loss_append, loss, ite_eq_right hne, loss, add_zero]

theorem Aligned.sum_le_loss (h : Aligned a tail N u w) (hf : StrictMono f)
    (hm : ∀ j, IsMismatch (w (f j))) (n m : ℕ) :
    (∑ j ∈ range (m + 1), (hi (a :: tail) w f n j - lo a tail N u w f n j + 1)) ≤
      loss (a :: tail) (n + 1) (initial w (f m + 1)) := by
  induction m with
  | zero =>
    rw [sum_range_succ, sum_range_zero, loss_succ (hm 0)]
    exact Nat.add_le_add (Nat.zero_le _) (h.length_bound hm n 0)
  | succ m ih =>
    rw [sum_range_succ, loss_succ (hm (m + 1))]
    have hle : f m + 1 ≤ f (m + 1) := hf (Nat.lt_succ_self _)
    exact Nat.add_le_add (ih.trans (loss_mono _ _ (initial_mono w hle)))
      (h.length_bound hm n _)

theorem Aligned.prefix_density (h : Aligned a tail N u w) (hf : StrictMono f)
    (hm : ∀ j, IsMismatch (w (f j))) {η : ℝ} (hη : 0 < η) {K : ℕ}
    (hd : ∀ n k, K ≤ k → 2 * (loss (a :: tail) n (initial w k) : ℝ) ≤
      η * extent (a :: tail) n (initial w k)) (n m : ℕ) (hM : K + 1 ≤ m) :
    (∑ j ∈ range (m + 1), (hi (a :: tail) w f n j - lo a tail N u w f n j + 1 : ℕ) : ℝ) ≤
      η * (hi (a :: tail) w f n m : ℝ) := by
  have hfm : m ≤ f m := hf.id_le m
  have hb : f m + 1 ≤ boundary (a :: tail) w n (f m + 1) :=
    (boundary_strict h.irr (a :: tail) n).id_le _
  have hhi : boundary (a :: tail) w n (f m + 1) ≤ 2 * hi (a :: tail) w f n m := by
    unfold hi lastPos
    omega
  have hhi' : (extent (a :: tail) (n + 1) (initial w (f m + 1)) : ℝ) ≤
      2 * hi (a :: tail) w f n m := by
    unfold boundary at hhi
    exact_mod_cast hhi
  have he := hd (n + 1) (f m + 1) (by omega)
  have htotal := he.trans (mul_le_mul_of_nonneg_left hhi' hη.le)
  have hbound : (loss (a :: tail) (n + 1) (initial w (f m + 1)) : ℝ) ≤
      η * (hi (a :: tail) w f n m : ℝ) := by linarith
  exact le_trans (by exact_mod_cast h.sum_le_loss hf hm n m) hbound

theorem displacement_tendsto [Fintype A] (hcard : 2 ≤ Fintype.card A)
    (hcov : ∀ i, i ∈ a :: tail) (N : ℕ) :
    Tendsto (displacement a tail N) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro n
  exact (show n ≤ n + 1 + N by omega).trans (iterate_length_gt hcard hcov (n + 1 + N)).le

theorem lower_scale (hC : Ratio (a :: tail) C) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c * displacement a tail N n ≤ (width (a :: tail) n [a] : ℝ) := by
  let p := a :: tail
  let B := width p (1 + N) [a] * C
  have hB : 0 < B := Nat.mul_pos (width_pos _ _ (List.cons_ne_nil a [])) hC.1
  have hp : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨1 / B, one_div_pos.mpr hp, ?_⟩
  intro n
  have hle : displacement a tail N n ≤ B * width p n [a] := by
    rw [displacement, Nat.add_assoc, width_add]
    exact hC.word _ _ _
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp, mul_comm]
  exact_mod_cast hle

theorem Aligned.lower_gaps (h : Aligned a tail N u w) (hC : Ratio (a :: tail) C)
    (hf : StrictMono f) (hm : ∀ j, IsMismatch (w (f j))) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c * displacement a tail N n ≤ (lo a tail N u w f n 0 : ℝ) ∧
      ∀ j, c * displacement a tail N n ≤
        (lo a tail N u w f n (j + 1) : ℝ) - hi (a :: tail) w f n j := by
  obtain ⟨c, hc, he⟩ := lower_scale hC N
  refine ⟨c, hc, fun n ↦ ⟨(he n).trans (by exact_mod_cast (h.gaps hf hm n).1), ?_⟩⟩
  intro j
  apply (he n).trans
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast (h.gaps hf hm n).2 j

theorem endpoint_bound [Fintype A] (hcard : 2 ≤ Fintype.card A)
    (hcov : ∀ i, i ∈ a :: tail) (hC : Ratio (a :: tail) C)
    (w : ℕ → Pair A) (f : ℕ → ℕ) (N j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, (hi (a :: tail) w f n j : ℝ) ≤ D * displacement a tail N n := by
  let v := (initial w (f j + 1)).flatMap Prod.fst
  let D := v.length * C + 1
  refine ⟨D, by exact_mod_cast (Nat.succ_pos (v.length * C)), ?_⟩
  intro n
  have hs : width (a :: tail) (n + 1) [a] ≤ displacement a tail N n :=
    (iterate_prefix hcard hcov (Nat.le_add_right (n + 1) N)).length_le
  have hle : hi (a :: tail) w f n j ≤ D * displacement a tail N n :=
    (Nat.sub_le _ 1).trans ((hC.word (n + 1) v a).trans
      (Nat.mul_le_mul (Nat.le_succ _) hs))
  exact_mod_cast hle

end

end Papers.periodic_ar_algebraic_transcendence.Sparse

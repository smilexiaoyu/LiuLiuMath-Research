/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Sparse.Stream

/-!
# Uniform prefix density for the chosen lift

A prefix meeting the end of the first full image is bounded by complete
images and one final image. Primitivity bounds that last image by a
fixed multiple of the first, independently of all inflation depths.
-/

namespace Papers.periodic_ar_algebraic_transcendence.Sparse

public section

open SymbolicDynamics.Substitution

open Filter

variable {A : Type*} [DecidableEq A] [Fintype A] {a : A} {tail : List A}
  {N C : ℕ} {u : ℕ → A} {w : ℕ → Pair A}

private theorem enclose_prefix (hw : Packed a tail N u w) (hC : Ratio (a :: tail) C)
    {k : ℕ} (hk : (pack a tail N (initial u 1)).length ≤ k) (n : ℕ) :
    ∃ j, initial w k <+: pack a tail N (initial u j) ∧
      extent (a :: tail) n (pack a tail N (initial u j)) ≤
        (1 + C) * extent (a :: tail) n (initial w k) := by
  let P (i : ℕ) := k < (pack a tail N (initial u i)).length
  have hg := pack_growth a tail N u
  have hex : ∃ j, P j := ⟨k + 1, hg.id_le (k + 1)⟩
  have hj : k < (pack a tail N (initial u (Nat.find hex))).length := Nat.find_spec hex
  have hj' : 1 < Nat.find hex := hg.lt_iff_lt.mp (hk.trans_lt hj)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
  have hi' : (pack a tail N (initial u i)).length ≤ k :=
    Nat.le_of_not_lt (Nat.find_min hex (show i < Nat.find hex by omega))
  have hpre := nested_prefix (hw i) (initial_prefix w k) (by rwa [initial_length])
  have hfirst := nested_prefix (hw 1) (initial_prefix w k) (by rwa [initial_length])
  refine ⟨Nat.find hex, nested_prefix (initial_prefix w k) (hw _) (by
    rw [initial_length]; exact hj.le), ?_⟩
  rw [hi, initial_succ, pack_append, extent_append, add_mul, one_mul]
  refine Nat.add_le_add (extent_mono _ _ hpre) ?_
  apply le_trans _ (Nat.mul_le_mul_left C (extent_mono _ _ hfirst))
  rw [pack_extent, pack_extent, initial, InfiniteWord.infSlice_one]
  exact hC.2 _ _ _

/-- The density level and threshold are fixed before the future depth is chosen. -/
theorem choose_depth {Γ : Finset (Pair A)}
    (hΓ : IsBalancedPairClosed (arSubstitution (a :: tail)) Γ)
    (hs : ∀ b, seed a b ∈ Γ) (hC : Ratio (a :: tail) C) (u : ℕ → A)
    {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (w : ℕ → Pair A), Packed a tail N u w ∧
      ∃ K : ℕ, ∀ n k, K ≤ k →
        2 * (loss (a :: tail) n (initial w k) : ℝ) ≤
          η * extent (a :: tail) n (initial w k) := by
  obtain ⟨r, hr, hr', hbound⟩ := absorption hΓ hC
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const
    (2 * (1 + (C : ℝ)))
  rw [zero_mul] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  obtain ⟨w, hw⟩ := exists_packed a tail N u
  refine ⟨N, w, hw, (pack a tail N (initial u 1)).length, ?_⟩
  intro n k hk
  let p := a :: tail
  obtain ⟨j, hpre, htotal⟩ := enclose_prefix hw hC hk n
  let l := pack a tail N (initial u j)
  have hfull : (loss p n l : ℝ) ≤ r ^ N * extent p n l := by
    unfold l pack
    rw [extent_expand _ _ _ (seeds_valid _ _ _)]
    exact hbound N n _ (seeds_mem hs tail _)
  have hpart : (loss p n (initial w k) : ℝ) ≤ loss p n l := by
    exact_mod_cast loss_mono p n hpre
  have htot : (extent p n l : ℝ) ≤ (1 + (C : ℝ)) * extent p n (initial w k) := by
    exact_mod_cast htotal
  calc
    _ ≤ 2 * (r ^ N * extent p n l) :=
      mul_le_mul_of_nonneg_left (hpart.trans hfull) (by norm_num)
    _ ≤ 2 * (r ^ N * ((1 + (C : ℝ)) * extent p n (initial w k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot (pow_nonneg hr N)) (by norm_num)
    _ = r ^ N * (2 * (1 + (C : ℝ))) * extent p n (initial w k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hN.le (Nat.cast_nonneg _)

end

end Papers.periodic_ar_algebraic_transcendence.Sparse

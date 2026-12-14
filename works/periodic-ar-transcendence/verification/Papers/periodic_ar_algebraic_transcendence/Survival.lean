/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Occurrence
public import Papers.periodic_ar_algebraic_transcendence.Seed

/-!
# Two actual full seed blocks on the same infinite subsequence

This addresses alignment and simultaneous nonvanishing. The blocks here are
whole expanded seeds. No sparseness claim about these blocks is made.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence

public section

open Filter

variable {A : Type*} {d : A → ℤ} {t : ℂ} {u : ℕ → A}

/-- Discrepancy on the interval of length `m` starting at `r`, against the
shift by `s`. Powers have the absolute index, with shifted digit first. -/
@[expose] def discrepancy (d : A → ℤ) (t : ℂ) (u : ℕ → A) (s r m : ℕ) : ℂ :=
  ∑ j : Fin m, ((d (u (r + j.val + s)) : ℂ) - d (u (r + j.val))) * t ^ (r + j.val)

theorem OccursAt.weighted_sum {pos m : ℕ} {w : List A} (hw : OccursAt u pos w)
    (hm : w.length = m) (d : A → ℤ) (t : ℂ) (r : ℕ) :
    (∑ j : Fin m, (d (u (pos + j.val)) : ℂ) * t ^ (r + j.val)) = t ^ r * P d t w := by
  subst m
  rw [P_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw j.val j.isLt, List.get_eq_getElem, pow_add]
  ring

/-- The exact sign and the absolute-position monomial for any aligned blocks. -/
theorem discrepancy_eq (d : A → ℤ) (t : ℂ) {s r : ℕ} {U V : List A}
    (hU : OccursAt u r U) (hV : OccursAt u (r + s) V) (he : V.length = U.length) :
    discrepancy d t u s r U.length = -(t ^ r) * (P d t U - P d t V) := by
  simp only [discrepancy, Nat.add_right_comm r _ s, sub_mul, Finset.sum_sub_distrib]
  rw [hV.weighted_sum he d t r, hU.weighted_sum rfl d t r]
  ring

/-- In a prefix `R X Y X`, the shift by `|X|` aligns `X Y` with `Y X`. -/
theorem discrepancy_commutator (d : A → ℤ) (t : ℂ) {R X Y : List A}
    (hp : WordPrefix (R ++ X ++ Y ++ X) u) :
    discrepancy d t u X.length R.length (X ++ Y).length =
      -(t ^ R.length) * (P d t (X ++ Y) - P d t (Y ++ X)) := by
  have hU : WordPrefix (R ++ (X ++ Y)) u := by
    rw [← List.append_assoc]
    exact hp.of_prefix (List.prefix_append _ _)
  have hV : WordPrefix ((R ++ X) ++ (Y ++ X)) u := by
    rwa [← List.append_assoc]
  have hv := hV.occurs
  rw [List.length_append] at hv
  exact discrepancy_eq d t hU.occurs hv (by simp [Nat.add_comm])

variable [DecidableEq A] {a b : A} {tail : List A}

/-- For fixed `t`, one fixed letter works at arbitrarily large levels. -/
theorem frequently_seed [Finite A] (ht : ‖t‖ < 1) (ht0 : t ≠ 0) (hd : Nonconstant d)
    (p : List A) (a : A) :
    ∃ b, b ≠ a ∧ ∃ᶠ h : ℕ in atTop,
      P d t ((morphism p)^[h] [a, b]) - P d t ((morphism p)^[h] [b, a]) ≠ 0 := by
  have hf := (Eventually.of_forall (f := (atTop : Filter ℕ))
    (seed_ne_zero ht ht0 hd p a)).frequently
  obtain ⟨b, hb⟩ := frequently_exists.mp hf
  obtain ⟨_, hba, _⟩ := hb.exists
  exact ⟨b, hba, hb.mono fun _ h => h.2⟩

variable [Fintype A] (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    (hu : IsLimitWord (a :: tail) a u)
include hcard hcov hu

theorem expanded_seed_discrepancy (d : A → ℤ) (t : ℂ) {R : List A}
    (hp : WordPrefix (R ++ [a, b, a]) u) (h : ℕ) :
    let f := (morphism (a :: tail))^[h]
    discrepancy d t u (f [a]).length (f R).length (f [a, b]).length =
      -(t ^ (f R).length) * (P d t (f [a, b]) - P d t (f [b, a])) := by
  dsimp only
  have he := iterate_fixed hcard hcov hu hp h
  rw [show [a, b, a] = [a] ++ [b] ++ [a] from rfl, iterate_append, iterate_append,
    iterate_append, ← List.append_assoc, ← List.append_assoc] at he
  rw [show [a, b] = [a] ++ [b] from rfl, show [b, a] = [b] ++ [a] from rfl,
    iterate_append, iterate_append]
  exact discrepancy_commutator d t he

/-- Two fixed locations before expansion yield two strictly separated nonzero
discrepancy sums at the same arbitrarily large levels. The word `Y` lies
between the two copies of `aba`. -/
theorem two_seed_survivors (ht : ‖t‖ < 1) (ht0 : t ≠ 0) (hd : Nonconstant d) :
    ∃ (b : A) (X Y : List A), b ≠ a ∧
      WordPrefix (X ++ [a, b, a] ++ Y ++ [a, b, a]) u ∧
      ∃ᶠ h : ℕ in atTop,
        let f := (morphism (a :: tail))^[h]
        let s := (f [a]).length
        let m := (f [a, b]).length
        let r₀ := (f X).length
        let r₁ := (f (X ++ [a, b, a] ++ Y)).length
        0 < r₀ ∧ 0 < m ∧ r₀ + m < r₁ ∧
          discrepancy d t u s r₀ m ≠ 0 ∧ discrepancy d t u s r₁ m ≠ 0 := by
  obtain ⟨b, hb, hf⟩ := frequently_seed ht ht0 hd (a :: tail) a
  obtain ⟨X, Y, hX, hp⟩ := two_aba_prefix hcard hcov hu hb
  have hp₀ : WordPrefix (X ++ [a, b, a]) u :=
    (hp.of_prefix (List.prefix_append _ _)).of_prefix (List.prefix_append _ _)
  refine ⟨b, X, Y, hb, hp, hf.mono ?_⟩
  intro h hn
  dsimp only
  refine ⟨iterate_length_pos _ _ hX, iterate_length_pos _ _ (by simp),
    ?_, ?_, ?_⟩
  · have hs := iterate_length_pos (a :: tail) h (w := [a]) Nat.one_pos
    rw [show [a, b, a] = [a, b] ++ [a] from rfl, iterate_append, iterate_append,
      iterate_append, List.length_append, List.length_append, List.length_append]
    omega
  · rw [expanded_seed_discrepancy hcard hcov hu d t hp₀]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ht0)) hn
  · rw [expanded_seed_discrepancy hcard hcov hu d t hp]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ht0)) hn

end

end Papers.periodic_ar_algebraic_transcendence

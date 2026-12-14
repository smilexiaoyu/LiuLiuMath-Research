/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Words
public import Mathlib.Data.Fintype.EquivFin

/-! # Existence, uniqueness and the fixed point property of the prefix limit -/

namespace Papers.periodic_ar_algebraic_transcendence

public section

variable {A : Type*}

/-- The whole finite word agrees with the stream, starting at zero. -/
@[expose] def WordPrefix (w : List A) (u : ℕ → A) : Prop :=
  ∀ j (hj : j < w.length), u j = w[j]

theorem WordPrefix.of_prefix {v w : List A} {u : ℕ → A} (hw : WordPrefix w u)
    (hv : v <+: w) : WordPrefix v u :=
  fun j hj => (hw j (Nat.lt_of_lt_of_le hj hv.length_le)).trans (hv.getElem hj).symm

variable [DecidableEq A]

/-- All the prefixes in the definition of the standard word, including level zero. -/
@[expose] def IsLimitWord (p : List A) (a : A) (u : ℕ → A) : Prop :=
  ∀ n : ℕ, WordPrefix ((morphism p)^[n] [a]) u

variable [Fintype A] {a : A} {tail : List A}

theorem proper_extension (hcard : 2 ≤ Fintype.card A) (hcov : ∀ b, b ∈ a :: tail) :
    ∃ v, 0 < v.length ∧ morphism (a :: tail) [a] = [a] ++ v := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨v, e⟩ := morphism_begins a tail (w := [a]) Nat.one_pos
  have hm := mem_morphism_of_mem_directive (hcov b) (w := [a]) Nat.one_pos
  refine ⟨v, List.length_pos_iff.mpr ?_, e⟩
  intro hv
  simp [e, hv, hb] at hm

theorem iterate_extends (hcard : 2 ≤ Fintype.card A) (hcov : ∀ b, b ∈ a :: tail)
    (n : ℕ) :
    ∃ v, 0 < v.length ∧ (morphism (a :: tail))^[n + 1] [a] =
      (morphism (a :: tail))^[n] [a] ++ v := by
  obtain ⟨v, hv, e⟩ := proper_extension hcard hcov
  refine ⟨_, iterate_length_pos (a :: tail) n hv, ?_⟩
  rw [Function.iterate_succ_apply, e, iterate_append]

theorem iterate_prefix (hcard : 2 ≤ Fintype.card A) (hcov : ∀ b, b ∈ a :: tail)
    {m n : ℕ} (hmn : m ≤ n) :
    (morphism (a :: tail))^[m] [a] <+: (morphism (a :: tail))^[n] [a] := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih =>
    obtain ⟨v, _, e⟩ := iterate_extends hcard hcov n
    exact ih.trans ⟨v, e.symm⟩

theorem iterate_length_gt (hcard : 2 ≤ Fintype.card A) (hcov : ∀ b, b ∈ a :: tail)
    (n : ℕ) : n < ((morphism (a :: tail))^[n] [a]).length := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    obtain ⟨v, hv, e⟩ := iterate_extends hcard hcov n
    rw [e, List.length_append]
    omega

theorem existsUnique_limitWord (hcard : 2 ≤ Fintype.card A) (hcov : ∀ b, b ∈ a :: tail) :
    ∃! u, IsLimitWord (a :: tail) a u := by
  have hg := iterate_length_gt hcard hcov
  let u := fun j : ℕ => ((morphism (a :: tail))^[j] [a])[j]'(hg j)
  refine ⟨u, ?_, ?_⟩
  · intro n j hj
    have h₁ := iterate_prefix hcard hcov (Nat.le_max_left j n)
    have h₂ := iterate_prefix hcard hcov (Nat.le_max_right j n)
    exact (h₁.getElem (hg j)).trans (h₂.getElem hj).symm
  · intro v hv
    funext j
    exact hv j j (hg j)

/-- Applying the substitution to any finite prefix again gives a prefix.
The image lengths are unbounded by `iterate_length_gt`. -/
theorem IsLimitWord.fixed (hcard : 2 ≤ Fintype.card A) (hcov : ∀ b, b ∈ a :: tail)
    {u : ℕ → A} (hu : IsLimitWord (a :: tail) a u)
    {w : List A} (hw : WordPrefix w u) : WordPrefix (morphism (a :: tail) w) u := by
  have hg := (iterate_length_gt hcard hcov w.length).le
  have hp : w <+: (morphism (a :: tail))^[w.length] [a] := by
    refine List.prefix_iff_getElem.mpr ⟨hg, fun j hj => ?_⟩
    exact (hw j hj).symm.trans (hu w.length j (Nat.lt_of_lt_of_le hj hg))
  obtain ⟨v, hv⟩ := hp
  have he := hu (w.length + 1)
  rw [Function.iterate_succ_apply', ← hv, morphism_append] at he
  exact he.of_prefix (List.prefix_append _ _)

end

end Papers.periodic_ar_algebraic_transcendence

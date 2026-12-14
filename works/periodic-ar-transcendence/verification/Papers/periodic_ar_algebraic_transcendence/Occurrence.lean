/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Limit

/-!
# Actual occurrences in the standard word

The adjacent pair `aa` occurs at the specified return. For `b ≠ a`, two
disjoint copies of `aba` exhibit two occurrences of the aligned seed
`(ab, ba)` against the one-letter shift. Only finite prefixes are used.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

variable {A : Type*} {u : ℕ → A}

/-- The finite word `w` occurs at position `r` in the zero-indexed stream `u`. -/
@[expose] def OccursAt (u : ℕ → A) (r : ℕ) (w : List A) : Prop :=
  ∀ j (hj : j < w.length), u (r + j) = w[j]

theorem WordPrefix.occurs {R w : List A} (h : WordPrefix (R ++ w) u) :
    OccursAt u R.length w := by
  intro j hj
  have hlt : R.length + j < (R ++ w).length := by
    rw [List.length_append]
    exact Nat.add_lt_add_left hj _
  rw [h _ hlt, List.getElem_append_right (Nat.le_add_right _ _)]
  simp

variable [DecidableEq A]

variable {a b : A} {tail : List A}

/-- The next block starts with `a`, including when the chosen `b` is
the last letter of the first block before the outer substitution. -/
theorem double_image_contains_aba (hcov : ∀ i, i ∈ a :: tail) (hb : b ≠ a) (x y : A) :
    ∃ l r, (morphism (a :: tail))^[2] [x, y] = l ++ [a, b, a] ++ r := by
  have hm := mem_morphism tail (mem_morphism_of_mem_directive (hcov b) (w := [x]) Nat.one_pos)
  obtain ⟨l, r, e⟩ := List.append_of_mem hm
  have hy := morphism_length_pos tail (morphism_length_pos (a :: tail) (w := [y]) Nat.one_pos)
  have hr : 0 < (r ++ morphism tail (morphism (a :: tail) [y])).length := by
    rw [List.length_append]
    exact Nat.add_pos_right _ hy
  obtain ⟨s, hs⟩ := morphism_begins a [] hr
  change (r ++ morphism tail (morphism (a :: tail) [y])).flatMap (L a) = a :: s at hs
  refine ⟨l.flatMap (L a), s, ?_⟩
  change (morphism tail (morphism (a :: tail) [x, y])).flatMap (L a) = _
  rw [show [x, y] = [x] ++ [y] from rfl, morphism_append, morphism_append, e,
    List.append_assoc, List.cons_append, List.flatMap_append, List.flatMap_cons, hs]
  simp [L, hb]

variable [Fintype A] (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    (hu : IsLimitWord (a :: tail) a u)
include hcard hcov hu

theorem iterate_fixed {w : List A} (hw : WordPrefix w u) (h : ℕ) :
    WordPrefix ((morphism (a :: tail))^[h] w) u := by
  induction h with
  | zero => exact hw
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact hu.fixed hcard hcov ih

/-- Lemma 2.2 at its precise zero-based position, without assuming an `aa` prefix. -/
theorem aa_at_return :
    OccursAt u ((morphism (a :: tail) [a]).length - 1) [a, a] := by
  obtain ⟨v, hv, e⟩ := proper_extension hcard hcov
  obtain ⟨l, hl⟩ := morphism_ends (a :: tail) a
  obtain ⟨r, hr⟩ := morphism_begins a tail hv
  have hp := hu 2
  change WordPrefix (morphism (a :: tail) (morphism (a :: tail) [a])) u at hp
  rw [e, morphism_append, hl, hr] at hp
  have hp' : WordPrefix ((l ++ [a, a]) ++ r) u := by simpa using hp
  rw [hl, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  exact (hp'.of_prefix (List.prefix_append _ _)).occurs

/-- Two fixed, disjoint seed locations strictly after the origin. -/
theorem two_aba_prefix (hb : b ≠ a) :
    ∃ X Y : List A, 0 < X.length ∧ WordPrefix (X ++ [a, b, a] ++ Y ++ [a, b, a]) u := by
  have hg := iterate_length_gt hcard hcov 4
  have hp := hu 4
  generalize (morphism (a :: tail))^[4] [a] = w at hp hg
  obtain ⟨x, y, z, v, w', hp'⟩ :
      ∃ x y z v w', WordPrefix ([x] ++ [y, z] ++ [v, w']) u := by
    rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨v, _ | ⟨w', r⟩⟩⟩⟩⟩ <;> simp at hg
    exact ⟨x, y, z, v, w', hp.of_prefix ⟨r, rfl⟩⟩
  have h₂ := iterate_fixed hcard hcov hu hp' 2
  obtain ⟨l₁, r₁, e₁⟩ := double_image_contains_aba hcov hb y z
  obtain ⟨l₂, r₂, e₂⟩ := double_image_contains_aba hcov hb v w'
  rw [iterate_append, iterate_append, e₁, e₂] at h₂
  let X := (morphism (a :: tail))^[2] [x] ++ l₁
  refine ⟨X, r₁ ++ l₂, ?_, ?_⟩
  · rw [show X = _ ++ l₁ from rfl, List.length_append]
    exact Nat.add_pos_left (iterate_length_pos _ _ (w := [x]) Nat.one_pos) _
  · have he : WordPrefix ((X ++ [a, b, a] ++ (r₁ ++ l₂) ++ [a, b, a]) ++ r₂) u := by
      simpa only [X, List.append_assoc] using h₂
    exact he.of_prefix (List.prefix_append _ _)

end

end Papers.periodic_ar_algebraic_transcendence

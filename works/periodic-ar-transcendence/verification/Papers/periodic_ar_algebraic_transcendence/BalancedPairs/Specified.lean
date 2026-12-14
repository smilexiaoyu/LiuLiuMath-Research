/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Spectral.StrictPisot
public import Papers.periodic_ar_algebraic_transcendence.BalancedPairs.Termination

/-!
# The prescribed return and the actual seed pairs

The adjacent tiles are at the end of the first image and the start of the
next. The stronger all-overlaps argument gives termination for the prefix
`[a]` itself. Each seed below is a consecutive return to this same prefix.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

open SymbolicDynamics.Substitution InfiniteWord

variable {A : Type*} [Fintype A] [DecidableEq A] {a : A} {tail : List A} {u : ℕ → A}

/-- The exact return between two successive tiles of type `a`, for every positive
length vector, in particular for every positive left Perron vector. -/
theorem arLimit_return_vector (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    (hu : IsLimitWord (a :: tail) a u) (ℓ : A → ℝ) (hℓ : ∀ b, 0 < ℓ b) :
    let k := (arSubstitution (a :: tail) a).length - 1
    IsConsecutiveOccurrence u [a] k (k + 1) ∧ 0 < ℓ a ∧
      (∑ i ∈ Finset.range (k + 1), ℓ (u i)) - (∑ i ∈ Finset.range k, ℓ (u i)) = ℓ a := by
  let k := (arSubstitution (a :: tail) a).length - 1
  have ha := aa_at_return hcard hcov hu
  have h0 : u k = a := ha 0 (by simp)
  have h1 : u (k + 1) = a := ha 1 (by simp)
  change IsConsecutiveOccurrence u [a] k (k + 1) ∧ 0 < ℓ a ∧ _
  exact ⟨⟨by omega, by simp [h0], by simp [h1], fun i hi hj ↦ by omega⟩,
    hℓ a, by simp [k, Finset.sum_range_succ, show u k = a from h0]⟩

open scoped Matrix in
/-- A positive left Perron roof realizes the prescribed return at its actual position. -/
theorem arLimit_perron_return (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    (hu : IsLimitWord (a :: tail) a u) :
    let M := (incidence (a :: tail)).map (Int.cast : ℤ → ℝ)
    let k := (arSubstitution (a :: tail) a).length - 1
    ∃ ℓ : A → ℝ, (∀ i, 0 < ℓ i) ∧ ℓ ᵥ* M = M.perronRoot • ℓ ∧
      IsConsecutiveOccurrence u [a] k (k + 1) ∧ 0 < ℓ a ∧
      (∑ i ∈ Finset.range (k + 1), ℓ (u i)) - (∑ i ∈ Finset.range k, ℓ (u i)) = ℓ a := by
  let : Nonempty A := ⟨a⟩
  have hM : ((incidence (a :: tail)).map (Int.cast : ℤ → ℝ)).IsStrictlyPositive := by
    intro i j
    change (0 : ℝ) < (incidence (a :: tail) i j : ℝ)
    exact_mod_cast incidence_pos hcov i j
  obtain ⟨_, ℓ, _, _, hℓ, _, _, he, _⟩ := Matrix.exists_perronProjection_of_isPrimitive
    hM.isPrimitive
  exact ⟨ℓ, hℓ, he, arLimit_return_vector hcard hcov hu ℓ hℓ⟩

/-- The actual limit word has a terminating balanced-pair algorithm at `[a]`. -/
theorem arLimit_terminatesWithCoincidence (hcard : 2 ≤ Fintype.card A)
    (hcov : ∀ i, i ∈ a :: tail) (hu : IsLimitWord (a :: tail) a u) :
    TerminatesWithCoincidence (arSubstitution (a :: tail)) u [a] :=
  BalancedPairs.terminatesWithCoincidence_of_isIrreduciblePisot
    (arSubstitution_isIrreduciblePisot hcard hcov) (arLimit_isFixedPoint hcard hcov hu)
    ⟨List.cons_ne_nil _ _, wordPrefix_iff_infSlice.mp (hu 0)⟩

namespace Sparse

/-- One elementary return pair for the first directive letter. -/
@[expose] def seed (a b : A) : List A × List A :=
  if b = a then ([a], [a]) else ([a, b], [b, a])

omit [Fintype A] in
theorem seed_irreducible (a b : A) : IsIrreducibleBalancedPair (seed a b) := by
  by_cases h : b = a
  · rw [seed, ite_eq_left h]
    exact IsCoincidence.isIrreducibleBalancedPair ⟨a, rfl⟩
  rw [seed, ite_eq_right h, isIrreducibleBalancedPair_iff_no_proper_prefix]
  refine ⟨⟨by simp, by simp, List.perm_iff_count.mp (List.Perm.swap b a [])⟩, ?_⟩
  intro k hk hlt hp
  change k < 2 at hlt
  obtain rfl : k = 1 := by omega
  have he := hp.2.2 a
  simp [h] at he

/-- The coincidence uses the actual `aa`; every other pair uses an actual
`aba` with no intervening `a`. -/
theorem seed_return (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    (hu : IsLimitWord (a :: tail) a u) (b : A) : seed a b ∈ returnBalancedPairs u [a] := by
  by_cases hb : b = a
  · let i := (arSubstitution (a :: tail) a).length - 1
    have hc : IsConsecutiveOccurrence u [a] i (i + 1) :=
      (arLimit_return_vector hcard hcov hu (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).1
    refine ⟨i, i + 1, hc, ?_⟩
    rw [seed, ite_eq_left hb, Nat.add_sub_cancel_left]
    exact Prod.ext hc.2.1.symm hc.2.2.1.symm
  obtain ⟨X, Y, _, hp⟩ := two_aba_prefix hcard hcov hu hb
  let i := (X ++ [a, b, a] ++ Y).length
  have ho := hp.occurs
  have h0 : u i = a := ho 0 (by simp)
  have h1 : u (i + 1) = b := ho 1 (by simp)
  have h2 : u (i + 2) = a := ho 2 (by simp)
  refine ⟨i, i + 2, ⟨by omega, by simp [h0], by simp [h2], ?_⟩, ?_⟩
  · intro j hj hj'
    rw [show j = i + 1 by omega]
    simp [h1, hb]
  · rw [seed, ite_eq_right hb, Nat.add_sub_cancel_left]
    simp only [List.length_singleton, show 2 = 1 + 1 from rfl, infSlice_add, infSlice_one,
      h0, h1, h2, List.singleton_append]

/-- The finite closed family covers every seed of the actual word. -/
theorem closed_seeds (hcard : 2 ≤ Fintype.card A) (hcov : ∀ i, i ∈ a :: tail)
    (hu : IsLimitWord (a :: tail) a u) :
    ∃ Γ, IsBalancedPairClosed (arSubstitution (a :: tail)) Γ ∧ ∀ b, seed a b ∈ Γ := by
  obtain ⟨_, Γ, hΓ, hreturn⟩ := arLimit_terminatesWithCoincidence hcard hcov hu
  refine ⟨Γ, hΓ.1, fun b ↦ hreturn _ (seed_return hcard hcov hu b) _ ?_⟩
  rw [decomposeBalancedPair_of_isIrreducibleBalancedPair (seed_irreducible a b)]
  exact List.mem_singleton_self _

end Sparse

end

end Papers.periodic_ar_algebraic_transcendence

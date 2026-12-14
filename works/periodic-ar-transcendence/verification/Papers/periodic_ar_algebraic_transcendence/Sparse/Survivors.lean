/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Sparse.Stream
public import Papers.periodic_ar_algebraic_transcendence.Survival
public import Mathlib.Data.Nat.Nth

/-!
# A common recurrent, nonzero factor

After the density level has been fixed, one seed has nonzero evaluation
at each future expansion. At least one of its actual irreducible factors
survives. Passing to a single factor on an infinite subsequence and using
two occurrences supplies the two fixed indices.
-/

namespace Papers.periodic_ar_algebraic_transcendence.Sparse

public section

open SymbolicDynamics.Substitution

open Filter

variable {A : Type*} [DecidableEq A] {d : A → ℤ} {t : ℂ}

/-- The polynomial difference of the two expanded rows. -/
@[expose] noncomputable def evaluation (p : List A) (d : A → ℤ) (t : ℂ)
    (n : ℕ) (q : Pair A) : ℂ :=
  P d t ((morphism p)^[n] q.1) - P d t ((morphism p)^[n] q.2)

theorem nonzero_factor (p : List A) (n : ℕ) {l : List (Pair A)}
    (hbal : ∀ q ∈ l, IsBalancedPair q)
    (hne : evaluation p d t n (l.flatMap Prod.fst, l.flatMap Prod.snd) ≠ 0) :
    ∃ q ∈ l, evaluation p d t n q ≠ 0 := by
  by_contra! hzero
  apply hne
  clear hne
  rw [evaluation, sub_eq_zero]
  induction l with
  | nil => rfl
  | cons q l ih =>
    have hq := sub_eq_zero.mp (hzero q (List.mem_cons_self ..))
    have ht := ih (fun b hb ↦ hbal b (List.mem_cons_of_mem q hb))
      (fun b hb ↦ hzero b (List.mem_cons_of_mem q hb))
    have hlen := width_eq_of_balanced (hbal q (List.mem_cons_self ..)) p n
    unfold width at hlen
    simp only [List.flatMap_cons, iterate_append, P_append, hq, ht, hlen]

variable [Fintype A] {a : A} {tail : List A} {N : ℕ}
  {u : ℕ → A} {w : ℕ → Pair A} {Γ : Finset (Pair A)}

private theorem Packed.survivor_at (hw : Packed a tail N u w) (hcov : ∀ i, i ∈ a :: tail)
    (hΓ : IsBalancedPairClosed (arSubstitution (a :: tail)) Γ) (hs : ∀ b, seed a b ∈ Γ)
    (hd : Nonconstant d) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) (n : ℕ) :
    ∃ q : Γ, (∀ k, ∃ i, k < i ∧ w i = q.val) ∧
      evaluation (a :: tail) d t (n + 1) q.val ≠ 0 := by
  let p := a :: tail
  obtain ⟨b, hb, he⟩ := seed_ne_zero ht ht0 hd p a (n + 1 + N)
  have hmem : ∀ q ∈ expand p N [seed a b], q ∈ Γ :=
    hΓ.mem_applyWord_balancedLift_iterate N (by simpa using hs b)
  have hbal (q) (hq : q ∈ expand p N [seed a b]) := (hΓ.1 q (hmem q hq)).isBalancedPair
  have hsingle : ∀ q ∈ [seed a b], IsBalancedPair q := by
    simpa only [List.mem_singleton, forall_eq] using (seed_irreducible a b).1
  have hne : evaluation p d t (n + 1)
      ((expand p N [seed a b]).flatMap Prod.fst, (expand p N [seed a b]).flatMap Prod.snd) ≠ 0 := by
    rw [expand_fst p N hsingle, expand_snd p N hsingle]
    simpa only [evaluation, List.flatMap_singleton, seed, ite_eq_right hb,
      Function.iterate_add_apply] using he
  obtain ⟨q, hq, hne⟩ := nonzero_factor p (n + 1) hbal hne
  exact ⟨⟨q, hmem q hq⟩, hw.recurs hcov hb hq, hne⟩

/-- Increasing enumeration of the actual mismatch positions, with two
occurrences of one surviving pair on the same cofinal subsequence. -/
theorem Packed.enumerate (hw : Packed a tail N u w) (hcov : ∀ i, i ∈ a :: tail)
    (hΓ : IsBalancedPairClosed (arSubstitution (a :: tail)) Γ) (hs : ∀ b, seed a b ∈ Γ)
    (hd : Nonconstant d) (ht : ‖t‖ < 1) (ht0 : t ≠ 0) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ j, IsMismatch (w (f j))) ∧
      (∀ k, (w k).1.length ≠ 1 → ∃ j, f j = k) ∧
      ∃ j₀ j₁, j₀ < j₁ ∧ ∃ᶠ n : ℕ in atTop,
        evaluation (a :: tail) d t (n + 1) (w (f j₀)) ≠ 0 ∧
          evaluation (a :: tail) d t (n + 1) (w (f j₁)) ≠ 0 := by
  have hf := (Eventually.of_forall (f := (atTop : Filter ℕ))
    (hw.survivor_at hcov hΓ hs hd ht ht0)).frequently
  obtain ⟨q, hq⟩ := frequently_exists.mp hf
  obtain ⟨n, hrec, he⟩ := hq.exists
  have hne : q.val.1.length ≠ 1 := by
    intro h
    obtain ⟨b, hb⟩ := isCoincidence_iff_isBalancedPair_length_one.mpr
      ⟨(hΓ.1 _ q.property).isBalancedPair, h⟩
    exact he (by rw [hb, evaluation, sub_self])
  let P (k : ℕ) := (w k).1.length ≠ 1
  have hinf : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    obtain ⟨i, hi, heq⟩ := hrec k
    exact ⟨i, show (w i).1.length ≠ 1 by rwa [heq], hi⟩
  let f := Nat.nth P
  have hmono : StrictMono f := Nat.nth_strictMono hinf
  have hcover (k : ℕ) (hk : P k) : ∃ j, f j = k := by
    rw [← Set.mem_range, show Set.range f = Set.ofPred P from Nat.range_nth_of_infinite hinf]
    exact hk
  refine ⟨f, hmono, ?_, hcover, ?_⟩
  · intro j
    exact ⟨hw.irreducible hΓ hs _, fun hc ↦ Nat.nth_mem_of_infinite hinf j
      (isCoincidence_iff_isBalancedPair_length_one.mp hc).2⟩
  · obtain ⟨i₀, _, he₀⟩ := hrec 0
    obtain ⟨i₁, hlt, he₁⟩ := hrec i₀
    obtain ⟨j₀, hj₀⟩ := hcover i₀ (by unfold P; rwa [he₀])
    obtain ⟨j₁, hj₁⟩ := hcover i₁ (by unfold P; rwa [he₁])
    refine ⟨j₀, j₁, hmono.lt_iff_lt.mp (by rwa [hj₀, hj₁]), ?_⟩
    rw [hj₀, hj₁, he₀, he₁]
    exact hq.mono fun _ h ↦ ⟨h.2, h.2⟩

end

end Papers.periodic_ar_algebraic_transcendence.Sparse

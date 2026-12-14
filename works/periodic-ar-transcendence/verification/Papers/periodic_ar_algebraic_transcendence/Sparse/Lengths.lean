/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.BalancedPairs.Specified

/-!
# Future lengths and absorption into coincidences

We measure each ancestor by the exact length of its expansion at the
future level under consideration. Primitivity gives a common letter-length
ratio at all levels. For a finite closed family the initial coincidence
therefore removes a fixed positive fraction of every mismatch, uniformly
in the future level.
-/

namespace Papers.periodic_ar_algebraic_transcendence.Sparse

public section

open SymbolicDynamics.Substitution

variable {A : Type*}

/-- A pair of finite words. -/
abbrev Pair (A : Type*) := List A × List A

variable [DecidableEq A]

/-- Exact symbolic length after a specified number of full periods. -/
@[expose] def width (p : List A) (n : ℕ) (w : List A) : ℕ := ((morphism p)^[n] w).length

theorem width_pos (p : List A) (n : ℕ) {w : List A} (hw : w ≠ []) : 0 < width p n w :=
  iterate_length_pos p n (List.length_pos_of_ne_nil hw)

theorem width_append (p : List A) (n : ℕ) (v w : List A) :
    width p n (v ++ w) = width p n v + width p n w := by
  simp only [width, iterate_append, List.length_append]

theorem width_add (p : List A) (n k : ℕ) (w : List A) :
    width p (n + k) w = width p n ((morphism p)^[k] w) := by
  simp only [width, Function.iterate_add_apply]

theorem width_nil (p : List A) (n : ℕ) : width p n [] = 0 := by
  simp only [width, ← morphism_repeatPeriod, morphism_nil, List.length_nil]

theorem width_eq_of_balanced {q : Pair A} (hq : IsBalancedPair q) (p : List A) (n : ℕ) :
    width p n q.1 = width p n q.2 := by
  have hp := hq.map_applyWord (arSubstitution_isNonErasing (repeatPeriod p n))
  simpa only [width, applyWord_arSubstitution, morphism_repeatPeriod] using hp.length_eq

/-- The symbolic length of a list of aligned pairs after a further expansion. -/
@[expose] def extent (p : List A) (n : ℕ) (l : List (Pair A)) : ℕ :=
  width p n (l.flatMap Prod.fst)

/-- The part of that length carried by irreducible pairs of length greater than one. -/
@[expose] def loss (p : List A) (n : ℕ) : List (Pair A) → ℕ
  | [] => 0
  | q :: l => (if q.1.length = 1 then 0 else width p n q.1) + loss p n l

theorem extent_nil (p : List A) (n : ℕ) : extent p n [] = 0 := width_nil p n

theorem extent_cons (p : List A) (n : ℕ) (q : Pair A) (l : List (Pair A)) :
    extent p n (q :: l) = width p n q.1 + extent p n l := by
  simp only [extent, List.flatMap_cons, width_append]

theorem extent_append (p : List A) (n : ℕ) (l r : List (Pair A)) :
    extent p n (l ++ r) = extent p n l + extent p n r := by
  simp only [extent, List.flatMap_append, width_append]

theorem loss_append (p : List A) (n : ℕ) (l r : List (Pair A)) :
    loss p n (l ++ r) = loss p n l + loss p n r := by
  induction l with
  | nil => simp [loss]
  | cons q l ih => simp only [List.cons_append, loss, ih, Nat.add_assoc]

theorem loss_le_extent (p : List A) (n : ℕ) (l : List (Pair A)) :
    loss p n l ≤ extent p n l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons q l ih =>
    rw [loss, extent_cons]
    exact Nat.add_le_add (by split <;> omega) ih

theorem extent_mono (p : List A) (n : ℕ) {l r : List (Pair A)} (h : l <+: r) :
    extent p n l ≤ extent p n r := by
  obtain ⟨s, rfl⟩ := h
  rw [extent_append]
  exact Nat.le_add_right _ _

theorem loss_mono (p : List A) (n : ℕ) {l r : List (Pair A)} (h : l <+: r) :
    loss p n l ≤ loss p n r := by
  obtain ⟨s, rfl⟩ := h
  rw [loss_append]
  exact Nat.le_add_right _ _

/-- One common ratio for every letter and every future depth. -/
@[expose] def Ratio (p : List A) (C : ℕ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (a b : A), width p n [a] ≤ C * width p n [b]

theorem exists_ratio [Finite A] {p : List A} (hcov : ∀ i, i ∈ p) : ∃ C, Ratio p C := by
  let := Fintype.ofFinite A
  simpa only [Ratio, width, applyWord_arSubstitution_eq] using
    (arSubstitution_isPrimitive hcov).exists_length_ratio_bound

theorem Ratio.word {p : List A} {C : ℕ} (h : Ratio p C) (n : ℕ) (w : List A) (a : A) :
    width p n w ≤ w.length * C * width p n [a] := by
  induction w with
  | nil => simp [width_nil]
  | cons b w ih =>
    rw [show b :: w = [b] ++ w from rfl, width_append, List.length_append,
      List.length_singleton, Nat.add_mul, Nat.add_mul, one_mul]
    exact Nat.add_le_add (h.2 n b a) ih

variable [Fintype A]

/-- A list of consecutive factors after iterating the canonical lift. -/
@[expose] def expand (p : List A) (N : ℕ) (l : List (Pair A)) : List (Pair A) :=
  (applyWord (balancedLift (arSubstitution p)))^[N] l

theorem expand_append (p : List A) (N : ℕ) (l r : List (Pair A)) :
    expand p N (l ++ r) = expand p N l ++ expand p N r :=
  applyWord_iterate_append _ _ _ _

theorem expand_fst (p : List A) (N : ℕ) {l : List (Pair A)}
    (h : ∀ q ∈ l, IsBalancedPair q) :
    (expand p N l).flatMap Prod.fst = (morphism p)^[N] (l.flatMap Prod.fst) := by
  simpa only [expand, applyWord_arSubstitution_eq] using
    flatMap_fst_applyWord_balancedLift_iterate (arSubstitution_isNonErasing p) N h

theorem expand_snd (p : List A) (N : ℕ) {l : List (Pair A)}
    (h : ∀ q ∈ l, IsBalancedPair q) :
    (expand p N l).flatMap Prod.snd = (morphism p)^[N] (l.flatMap Prod.snd) := by
  simpa only [expand, applyWord_arSubstitution_eq] using
    flatMap_snd_applyWord_balancedLift_iterate (arSubstitution_isNonErasing p) N h

theorem extent_expand (p : List A) (n N : ℕ) {l : List (Pair A)}
    (h : ∀ q ∈ l, IsBalancedPair q) :
    extent p n (expand p N l) = extent p (n + N) l := by
  rw [extent, expand_fst p N h, extent, width_add]

/-- The first elementary substitution makes the first letter of the two rows
equal. Irreducibility forces the corresponding initial factor to be a singleton. -/
theorem lift_initial (a : A) (tail : List A) {q : Pair A} (hq : IsBalancedPair q) :
    ∃ r, balancedLift (arSubstitution (a :: tail)) q = ([a], [a]) :: r := by
  have hb := hq.mapPair (arSubstitution_isNonErasing (a :: tail))
  obtain ⟨v, hv⟩ := morphism_begins a tail (List.length_pos_of_ne_nil hq.1)
  obtain ⟨w, hw⟩ := morphism_begins a tail (List.length_pos_of_ne_nil hq.2.1)
  have he : mapPair (arSubstitution (a :: tail)) q = (a :: v, a :: w) := by
    simp only [mapPair, applyWord_arSubstitution, hv, hw]
  rw [balancedLift_def, he]
  rw [he] at hb
  have hc : IsCoincidence ([a], [a]) := ⟨a, rfl⟩
  have hperm : v.Perm w := by
    apply List.perm_iff_count.mpr
    intro i
    have hi := hb.2.2 i
    simp only [List.count_cons] at hi
    omega
  by_cases h : v = []
  · have h' : w = [] := List.length_eq_zero_iff.mp (by rw [← hperm.length_eq, h]; rfl)
    subst v w
    exact ⟨[], decomposeBalancedPair_of_isIrreducibleBalancedPair hc.isIrreducibleBalancedPair⟩
  have hw' : w ≠ [] := by
    intro hw'
    exact h (List.length_eq_zero_iff.mp (by rw [hperm.length_eq, hw']; rfl))
  have ht : IsBalancedPair (v, w) := ⟨h, hw', List.perm_iff_count.mp hperm⟩
  refine ⟨decomposeBalancedPair (v, w), ?_⟩
  change decomposeBalancedPair ([a] ++ v, [a] ++ w) = _
  rw [decomposeBalancedPair_append hc.isBalancedPair ht,
    decomposeBalancedPair_of_isIrreducibleBalancedPair hc.isIrreducibleBalancedPair]
  rfl

private theorem loss_coincidence (p : List A) (n : ℕ) (a : A) :
    loss p n (balancedLift (arSubstitution p) ([a], [a])) = 0 := by
  rw [balancedLift_coincidence]
  induction arSubstitution p a with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, loss, List.length_singleton, ite_true, ih, zero_add]

private theorem extent_lift (p : List A) (n : ℕ) {q : Pair A} (hq : IsBalancedPair q) :
    extent p n (balancedLift (arSubstitution p) q) = width p (n + 1) q.1 := by
  obtain ⟨_, hf, _⟩ := decomposeBalancedPair_spec (hq.mapPair (arSubstitution_isNonErasing p))
  rw [extent, balancedLift_def, hf, width_add]
  simp only [mapPair, applyWord_arSubstitution, Function.iterate_one]

/-- The uniform fractional loss holds at every future depth, including zero. -/
theorem exists_loss_step {a : A} {tail : List A} {Γ : Finset (Pair A)}
    (hΓ : IsBalancedPairClosed (arSubstitution (a :: tail)) Γ)
    {C : ℕ} (hC : Ratio (a :: tail) C) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n (l : List (Pair A)), (∀ q ∈ l, q ∈ Γ) →
      (loss (a :: tail) n (expand (a :: tail) 1 l) : ℝ) ≤
        r * loss (a :: tail) (n + 1) l := by
  let p := a :: tail
  let K := Γ.sup (fun q ↦ (morphism p q.1).length * C) + 1
  have hk : 0 < K := Nat.succ_pos _
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast hk
  let r : ℝ := 1 - 1 / K
  have hr : 0 ≤ r := sub_nonneg.mpr (div_le_self zero_le_one hk')
  have hlt : r < 1 := sub_lt_self _ (one_div_pos.mpr (zero_lt_one.trans_le hk'))
  refine ⟨r, hr, hlt, ?_⟩
  have each (n : ℕ) (q : Pair A) (hq : q ∈ Γ) :
      (loss p n (balancedLift (arSubstitution p) q) : ℝ) ≤
        r * (if q.1.length = 1 then (0 : ℕ) else width p (n + 1) q.1 : ℕ) := by
    have hb := (hΓ.1 _ hq).isBalancedPair
    by_cases h1 : q.1.length = 1
    · obtain ⟨b, rfl⟩ := isCoincidence_iff_isBalancedPair_length_one.mpr ⟨hb, h1⟩
      rw [loss_coincidence, ite_eq_left h1, Nat.cast_zero, mul_zero]
    rw [ite_eq_right h1]
    have hsize : width p (n + 1) q.1 ≤ K * width p n [a] := by
      rw [width_add, Function.iterate_one]
      exact (hC.word n _ a).trans (Nat.mul_le_mul_right _
        (Nat.le_succ_of_le (Finset.le_sup (f := fun q ↦ (morphism p q.1).length * C) hq)))
    have hdrop : width p n [a] + loss p n (balancedLift (arSubstitution p) q) ≤
        width p (n + 1) q.1 := by
      obtain ⟨s, hs⟩ := lift_initial a tail hb
      rw [← extent_lift p n hb, show balancedLift (arSubstitution p) q = _ from hs,
        extent_cons, loss, ite_eq_left (show [a].length = 1 from rfl), zero_add]
      exact Nat.add_le_add_left (loss_le_extent p n s) _
    have he : (width p (n + 1) q.1 : ℝ) / K ≤ width p n [a] := by
      rw [div_le_iff₀ (zero_lt_one.trans_le hk'), mul_comm]
      exact_mod_cast hsize
    have hd : (width p n [a] : ℝ) + loss p n (balancedLift (arSubstitution p) q) ≤
        width p (n + 1) q.1 := by exact_mod_cast hdrop
    rw [show r = 1 - 1 / K from rfl, sub_mul, one_mul, one_div, inv_mul_eq_div]
    linarith
  intro n l hl
  induction l with
  | nil => simp [expand, loss]
  | cons q l ih =>
    have hq := each n q (hl q (by simp))
    have ht := ih (fun b hb ↦ hl b (List.mem_cons_of_mem q hb))
    simp only [expand, Function.iterate_one, applyWord_cons, loss_append, loss,
      Nat.cast_add, mul_add] at ht ⊢
    exact add_le_add hq ht

theorem absorption {a : A} {tail : List A} {Γ : Finset (Pair A)}
    (hΓ : IsBalancedPairClosed (arSubstitution (a :: tail)) Γ)
    {C : ℕ} (hC : Ratio (a :: tail) C) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ N n (l : List (Pair A)), (∀ q ∈ l, q ∈ Γ) →
      (loss (a :: tail) n (expand (a :: tail) N l) : ℝ) ≤
        r ^ N * extent (a :: tail) (n + N) l := by
  obtain ⟨r, hr, hr', hstep⟩ := exists_loss_step hΓ hC
  refine ⟨r, hr, hr', ?_⟩
  intro N
  induction N with
  | zero =>
    intro n l _
    rw [pow_zero, one_mul, Nat.add_zero]
    exact_mod_cast loss_le_extent (a :: tail) n l
  | succ N ih =>
    intro n l hl
    have hm := hΓ.mem_applyWord_balancedLift_iterate N hl
    have hs := hstep n _ hm
    change (loss _ _ (expand _ 1 (expand _ N l)) : ℝ) ≤ _ at hs
    rw [show expand (a :: tail) (N + 1) l =
        expand (a :: tail) 1 (expand (a :: tail) N l) from Function.iterate_succ_apply' _ _ _]
    refine hs.trans ((mul_le_mul_of_nonneg_left (ih (n + 1) l hl) hr).trans ?_)
    rw [← mul_assoc, ← pow_succ', show n + 1 + N = n + (N + 1) by omega]

end

end Papers.periodic_ar_algebraic_transcendence.Sparse

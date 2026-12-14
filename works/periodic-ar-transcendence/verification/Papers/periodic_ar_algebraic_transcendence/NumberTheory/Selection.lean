/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.Gap
import Papers.periodic_ar_algebraic_transcendence.NumberTheory.IntervalCover
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Filter.Finite

/-!
# Choosing a finite prefix and its support

The rate and the positive fraction of the tail exponent are fixed before choosing
the witness. The endpoint constant is taken only after choosing the common pair of
survivors. The support is frozen last, inside that same frequent set.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence.FixedBase

public section

open NumberField Height Finset

open Filter

variable {K : Type*} [Field K] [NumberField K] {a : ℕ → ℤ}
  {b : K} {β : ℂ} {η D r : ℝ}

/-- A finite prefix of the intervals, its support, and a distinguished survivor. -/
structure Selection where
  /-- Zero-based index of the last interval in the chosen prefix. -/
  m : ℕ
  /-- Indices of the retained nonzero intervals on the common frequent set. -/
  J : Finset ℕ
  within : J ⊆ range (m + 1)
  /-- The first of the two guaranteed survivors, used in the second form. -/
  k : J
  card : 2 ≤ J.card

namespace Selection

variable (p : Selection) (W : SparseMismatchWitness a β η)

/-- All the retained coordinates are active, with no other active index in the prefix. -/
@[expose] def active (b : K) (n : ℕ) : Prop :=
  ∀ i ∈ range (p.m + 1), i ∈ p.J ↔ term W b n i ≠ 0

/-- The three exponent bounds used in the two products. -/
@[expose] def bounds (A r : ℝ) (n : ℕ) : Prop :=
  W.shift n ≤ W.hi n p.m ∧
  A * W.shift n ≤ r * W.hi n p.m ∧
  A * (W.hi n p.k + 1 : ℕ) ≤ r * W.hi n p.m ∧
  A * (∑ i : p.J, ((W.hi n i - W.lo n i + 1 : ℕ) : ℝ)) ≤ r * W.hi n p.m

omit [NumberField K] in
theorem retained {n : ℕ} (h : p.active W b n) (i : p.J) : term W b n i ≠ 0 :=
  (h i (p.within i.property)).mp i.property

omit [NumberField K] in
theorem retained_sum {n : ℕ} (h : p.active W b n) :
    ∑ i : p.J, term W b n i = ∑ i ∈ range (p.m + 1), term W b n i := by
  rw [← sum_subset p.within (fun i hi hj => not_ne_iff.mp (mt (h i hi).mpr hj))]
  exact sum_attach p.J (term W b n)

theorem endpoint_le (n : ℕ) (i : p.J) : W.hi n i ≤ W.hi n p.m :=
  (W.hi_strictMono n).monotone (Nat.le_of_lt_succ (mem_range.mp (p.within i.property)))

theorem length_le (n : ℕ) :
    (∑ i : p.J, ((W.hi n i - W.lo n i + 1 : ℕ) : ℝ)) ≤
      ∑ i ∈ range (p.m + 1), ((W.hi n i - W.lo n i + 1 : ℕ) : ℝ) := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg p.within (fun _ _ _ => Nat.cast_nonneg _))
  exact (sum_attach p.J (fun i => ((W.hi n i - W.lo n i + 1 : ℕ) : ℝ))).le

end Selection

/-- A single prefix length works eventually for all three size constraints. -/
private theorem large_prefix (W : SparseMismatchWitness a β η) {R : ℝ} (m₀ : ℕ) :
    ∃ m ≥ m₀, ∀ᶠ n in atTop, R * W.shift n ≤ W.hi n m := by
  obtain ⟨δ, hδ, he⟩ := W.lower_gaps
  obtain ⟨m, hm⟩ := exists_nat_gt (R / δ)
  let k := max m₀ m
  refine ⟨k, le_max_left _ _, ?_⟩
  filter_upwards [he] with n hn
  have H (j : ℕ) : (j : ℝ) * (δ * W.shift n) ≤ W.hi n j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h : (W.lo n (j + 1) : ℝ) ≤ W.hi n (j + 1) :=
        Nat.cast_le.mpr (W.interval_nonempty n _)
      rw [Nat.cast_succ]
      linarith [hn.2 j]
  have hk : R ≤ (k : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (hm.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
  exact (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (W.shift n))).trans
    (by rw [mul_assoc]; exact H k)

omit [NumberField K] in
private theorem freeze (W : SparseMismatchWitness a β η) (b : K) {j₀ j₁ m : ℕ}
    (hj : j₀ < j₁) (hm : j₁ ≤ m)
    (hf : ∃ᶠ n in atTop, term W b n j₀ ≠ 0 ∧ term W b n j₁ ≠ 0) :
    ∃ p : Selection, p.m = m ∧ p.k.val = j₀ ∧ ∃ᶠ n in atTop, p.active W b n := by
  classical
  let u := range (m + 1)
  have h : ∃ᶠ n in atTop, ∃ J ∈ u.powerset,
      j₀ ∈ J ∧ j₁ ∈ J ∧ ∀ i ∈ u, i ∈ J ↔ term W b n i ≠ 0 := by
    refine hf.mono fun n hn => ?_
    refine ⟨u.filter (fun i => term W b n i ≠ 0), mem_powerset.mpr (filter_subset _ _),
      mem_filter.mpr ⟨mem_range.mpr (by omega), hn.1⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega), hn.2⟩, ?_⟩
    intro i hi
    simp [hi]
  obtain ⟨J, hJ, hfreq⟩ := (frequently_exists_finset _).mp h
  obtain ⟨_, h₀, h₁, _⟩ := hfreq.exists
  have hcard : 2 ≤ J.card := by
    have hs : ({j₀, j₁} : Finset ℕ) ⊆ J := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact h₀
      · exact h₁
    simpa [hj.ne] using card_le_card hs
  exact ⟨⟨m, J, mem_powerset.mp hJ, ⟨j₀, h₀⟩, hcard⟩, rfl, rfl,
    hfreq.mono fun _ hn => hn.2.2⟩

/-- Select the two actual survivors, obtain the fixed endpoint bound for the first,
take a sufficiently long prefix, and pass to a single support. -/
theorem select (W : SparseMismatchWitness a β η) (q : Control b D)
    (φ : K →+* ℂ) (hφ : φ b = β) (hr : 0 < r) (hη : q.rate * η ≤ r) :
    ∃ p : Selection, (∃ᶠ n in atTop, p.active W b n) ∧
      ∀ᶠ n in atTop, p.bounds W q.rate r n := by
  obtain ⟨j₀, j₁, hj, hf⟩ := W.two_survivors
  have hsurvive : ∃ᶠ n in atTop, term W b n j₀ ≠ 0 ∧ term W b n j₁ ≠ 0 := by
    refine hf.mono fun n hn => ?_
    have H (j : ℕ) : φ (term W b n j) =
        mismatchBlock a β (W.shift n) (W.lo n j) (W.hi n j) := by
      rw [term, map_block, hφ]
    exact ⟨fun h => hn.1 (by rw [← H, h, map_zero]), fun h => hn.2 (by rw [← H, h, map_zero])⟩
  obtain ⟨C, hC, he⟩ := W.fixed_endpoint_bound j₀
  obtain ⟨m₀, hd⟩ := W.prefix_density
  let R := max 1 (q.rate * (C + 1) / r)
  obtain ⟨m, hm, hT⟩ := large_prefix W (R := R) (max j₁ m₀)
  obtain ⟨p, hpm, hpk, hp⟩ := freeze W b hj ((le_max_left _ _).trans hm) hsurvive
  refine ⟨p, hp, ?_⟩
  filter_upwards [he, hd, hT, W.shift_tendsto.eventually (eventually_ge_atTop 1)]
    with n hen hdn hTn hsn
  have hs : (1 : ℝ) ≤ W.shift n := by exact_mod_cast hsn
  have hT' : (W.shift n : ℝ) ≤ W.hi n m :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)).trans hTn
  have hE : q.rate * ((C + 1) * W.shift n) ≤ r * W.hi n m := by
    have hl : q.rate * (C + 1) ≤ R * r := (div_le_iff₀ hr).mp (le_max_right _ _)
    calc
      _ = q.rate * (C + 1) * W.shift n := by ring
      _ ≤ R * r * W.shift n := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
      _ = r * (R * W.shift n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hTn hr.le
  have ha := p.length_le W n
  rw [hpm] at ha
  unfold Selection.bounds
  rw [hpm, hpk]
  refine ⟨Nat.cast_le (α := ℝ) |>.mp hT', ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith : 1 ≤ C + 1))
      q.rate_pos.le).trans hE
  · rw [Nat.cast_add, Nat.cast_one]
    exact (mul_le_mul_of_nonneg_left (by linarith : (W.hi n j₀ : ℝ) + 1 ≤
      (C + 1) * W.shift n) q.rate_pos.le).trans hE
  · refine (mul_le_mul_of_nonneg_left
      (ha.trans (hdn m ((le_max_right _ _).trans hm))) q.rate_pos.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)

end

end Papers.periodic_ar_algebraic_transcendence.FixedBase

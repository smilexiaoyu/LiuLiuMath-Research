/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.FixedBaseTarget
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union

/-!
# Closed mismatch intervals and exact prefix truncation

Only the cover, nonempty-interval, and interval-order fields of the exact
fixed-base witness are used. No estimate or extra recurrence hypothesis is
inserted. In particular a prefix ending at `hi n m` includes that endpoint.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

open scoped BigOperators

variable {a : ℕ → ℤ} {β : ℂ} {η : ℝ}

/-- The left endpoints increase strictly. -/
theorem SparseMismatchWitness.lo_strictMono (w : SparseMismatchWitness a β η) (n : ℕ) :
    StrictMono (w.lo n) :=
  strictMono_nat_of_lt_succ fun j =>
    lt_of_le_of_lt (w.interval_nonempty n j) (w.interval_order n j)

/-- The right endpoints increase strictly. -/
theorem SparseMismatchWitness.hi_strictMono (w : SparseMismatchWitness a β η) (n : ℕ) :
    StrictMono (w.hi n) :=
  strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (w.interval_order n j) (w.interval_nonempty n (j + 1))

/-- Every later interval starts after the end of an earlier one. -/
theorem SparseMismatchWitness.hi_lt_lo_of_lt (w : SparseMismatchWitness a β η)
    (n : ℕ) {j k : ℕ} (hjk : j < k) : w.hi n j < w.lo n k :=
  lt_of_lt_of_le (w.interval_order n j)
    ((w.lo_strictMono n).monotone (Nat.succ_le_of_lt hjk))

/-- Distinct closed mismatch intervals are disjoint. -/
theorem SparseMismatchWitness.interval_disjoint (w : SparseMismatchWitness a β η)
    (n : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Finset.Icc (w.lo n j) (w.hi n j)) (Finset.Icc (w.lo n k) (w.hi n k)) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hk
  have hji := Finset.mem_Icc.mp hi
  have hki := Finset.mem_Icc.mp hk
  rcases lt_or_gt_of_ne hjk with hjk | hkj
  · exact (not_lt_of_ge hji.2) ((w.hi_lt_lo_of_lt n hjk).trans_le hki.1)
  · exact (not_lt_of_ge hki.2) ((w.hi_lt_lo_of_lt n hkj).trans_le hji.1)

/-- The union of the first `m+1` actual closed intervals. -/
@[expose] def SparseMismatchWitness.prefixUnion (w : SparseMismatchWitness a β η)
    (n m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).biUnion fun j => Finset.Icc (w.lo n j) (w.hi n j)

/-- The union of the first `m+1` intervals lies in the closed prefix ending at
the right endpoint of interval `m`. -/
theorem SparseMismatchWitness.prefixUnion_subset_range (w : SparseMismatchWitness a β η)
    (n m : ℕ) : w.prefixUnion n m ⊆ Finset.range (w.hi n m + 1) := by
  intro i hi
  obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hle : i ≤ w.hi n m :=
    (Finset.mem_Icc.mp hij).2.trans ((w.hi_strictMono n).monotone hjm)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)

/-- A position in the closed prefix which is outside its interval union has
zero discrepancy. This is precisely where the complete-cover field is used. -/
theorem SparseMismatchWitness.discrepancy_eq_zero_of_not_mem_prefixUnion
    (w : SparseMismatchWitness a β η) (n m : ℕ) {i : ℕ}
    (hi : i ≤ w.hi n m) (hnot : i ∉ w.prefixUnion n m) :
    a (w.shift n + i) - a i = 0 := by
  classical
  apply sub_eq_zero.mpr
  by_contra hne
  obtain ⟨j, hlo, hhi⟩ := w.cover n i hne
  have hjm : j ≤ m := by
    by_contra h
    have hmj : m < j := Nat.lt_of_not_ge h
    exact (not_lt_of_ge hi) ((w.hi_lt_lo_of_lt n hmj).trans_le hlo)
  apply hnot
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjm),
    Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩

/-- The first `m+1` mismatch blocks sum to the complete normalized discrepancy
prefix, with the endpoint included and no additional initial term. -/
theorem SparseMismatchWitness.sum_mismatchBlock_eq_prefix
    (w : SparseMismatchWitness a β η) (n m : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
      mismatchBlock a β (w.shift n) (w.lo n j) (w.hi n j)) =
      ∑ i ∈ Finset.range (w.hi n m + 1),
        ((a (w.shift n + i) - a i : ℤ) : ℂ) / β ^ (i + 1) := by
  classical
  let f : ℕ → ℂ := fun i => ((a (w.shift n + i) - a i : ℤ) : ℂ) / β ^ (i + 1)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ)
      (fun j => Finset.Icc (w.lo n j) (w.hi n j)) := by
    intro j _ k _ hjk
    exact w.interval_disjoint n hjk
  calc
    (∑ j ∈ Finset.range (m + 1),
        mismatchBlock a β (w.shift n) (w.lo n j) (w.hi n j)) =
        ∑ i ∈ w.prefixUnion n m, f i := by
      simp only [mismatchBlock]
      exact (Finset.sum_biUnion hdisj).symm
    _ = ∑ i ∈ Finset.range (w.hi n m + 1), f i := by
      refine Finset.sum_subset (w.prefixUnion_subset_range n m) ?_
      intro i hi hnot
      have hz := w.discrepancy_eq_zero_of_not_mem_prefixUnion n m
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hnot
      simp only [f, hz, Int.cast_zero, zero_div]

/-- Every position before the first interval has zero discrepancy. -/
theorem SparseMismatchWitness.discrepancy_eq_zero_before_first
    (w : SparseMismatchWitness a β η) (n : ℕ) {i : ℕ} (hi : i < w.lo n 0) :
    a (w.shift n + i) - a i = 0 := by
  classical
  apply sub_eq_zero.mpr
  by_contra hne
  obtain ⟨j, hlo, _⟩ := w.cover n i hne
  have hfirst : w.lo n 0 ≤ w.lo n j := (w.lo_strictMono n).monotone (Nat.zero_le j)
  exact (not_le_of_gt hi) (hfirst.trans hlo)

end

end Papers.periodic_ar_algebraic_transcendence

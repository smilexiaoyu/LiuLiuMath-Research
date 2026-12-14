/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Exact fixed-base sparse-mismatch target

This module records the interface proved by `fixedBaseTranscendence` in
NumberTheory.FixedBase. No axiom or placeholder proof is introduced.

The base `β` is fixed before the density parameter is quantified. The witness
data, two interval indices, and common infinite subsequence may all depend on
that base and that density. The interval numbering starts at zero; there is
no artificial interval `{0}`. All intervals represent possible discrepancies
between the original word and its shift. The exponent is exactly `-i-1`.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

open Filter
open scoped BigOperators

/-- The normalized contribution of a closed mismatch interval. -/
@[expose] noncomputable def mismatchBlock (a : ℕ → ℤ) (β : ℂ) (s lo hi : ℕ) : ℂ :=
  ∑ i ∈ Finset.Icc lo hi, ((a (s + i) - a i : ℤ) : ℂ) / β ^ (i + 1)

/-- Sparse mismatch data for a single already fixed base and density. -/
structure SparseMismatchWitness (a : ℕ → ℤ) (β : ℂ) (η : ℝ) where
  /-- The natural-number shift used for the comparison at each scale. -/
  shift : ℕ → ℕ
  /-- The inclusive left endpoint of each interval, indexed by scale and interval. -/
  lo : ℕ → ℕ → ℕ
  /-- The inclusive right endpoint of each interval, indexed by scale and interval. -/
  hi : ℕ → ℕ → ℕ
  shift_tendsto : Tendsto shift atTop atTop
  interval_nonempty : ∀ n j, lo n j ≤ hi n j
  interval_order : ∀ n j, hi n j < lo n (j + 1)
  cover : ∀ n i, a (shift n + i) ≠ a i → ∃ j, lo n j ≤ i ∧ i ≤ hi n j
  prefix_density : ∃ m₀ : ℕ, ∀ᶠ n in atTop, ∀ m ≥ m₀,
    (∑ j ∈ Finset.range (m + 1), (hi n j - lo n j + 1 : ℕ) : ℝ) ≤
      η * (hi n m : ℝ)
  lower_gaps : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    c * (shift n : ℝ) ≤ (lo n 0 : ℝ) ∧
      ∀ j, c * (shift n : ℝ) ≤ (lo n (j + 1) : ℝ) - (hi n j : ℝ)
  fixed_endpoint_bound : ∀ j, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    (hi n j : ℝ) ≤ C * (shift n : ℝ)
  two_survivors : ∃ j₀ j₁ : ℕ, j₀ < j₁ ∧ ∃ᶠ n in atTop,
    mismatchBlock a β (shift n) (lo n j₀) (hi n j₀) ≠ 0 ∧
      mismatchBlock a β (shift n) (lo n j₁) (hi n j₁) ≠ 0

/-- The fixed-base interface, proved in NumberTheory.FixedBase. Its conclusion
asserts convergence to a transcendental value. It permits bounded negative
digits, repeated digits, and an arbitrary complex algebraic base of norm > 1. -/
@[expose] def FixedBaseTranscendenceStatement : Prop :=
  ∀ (a : ℕ → ℤ), (∃ B : ℕ, ∀ i, |a i| ≤ (B : ℤ)) →
    ∀ β : ℂ, IsAlgebraic ℚ β → 1 < ‖β‖ →
      (∀ η : ℝ, 0 < η → Nonempty (SparseMismatchWitness a β η)) →
        ∃ α : ℂ, HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) α ∧
          Transcendental ℚ α

end

end Papers.periodic_ar_algebraic_transcendence

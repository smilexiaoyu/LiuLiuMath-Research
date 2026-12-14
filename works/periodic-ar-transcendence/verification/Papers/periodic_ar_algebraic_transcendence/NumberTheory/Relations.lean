/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.ProductBounds
import Papers.periodic_ar_algebraic_transcendence.NumberTheory.TailLimits

/-!
# Consequences of the two fixed relations

We retain the exact support predicate in each frequent set. The first relation
eliminates the prefix and locates the putative value in the base field. A nonzero
second relation is impossible by the same gap estimate with zero core.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence.FixedBase

public section

open NumberField Height Finset

open Filter
open scoped Topology

variable {K : Type*} [Field K] [NumberField K] {a : ℕ → ℤ}
  {b : K} {β α : ℂ} {η D : ℝ} {B : ℕ}

namespace Selection

variable (p : Selection) (W : SparseMismatchWitness a β η)

theorem remove_prefix (ha : Digits a D) (hB : ∀ i, |a i| ≤ (B : ℤ))
    (hβ : 1 < ‖β‖) (φ : K →+* ℂ) (hφ : φ b = β)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) α)
    {c : Index p.J → K} (hc : c ≠ 0)
    (hf : ∃ᶠ n in atTop, p.active W b n ∧ ∑ i, c i * p.point W b n i = 0) :
    (∃ x : K, φ x = α) ∧ ∃ᶠ n in atTop, p.active W b n ∧
      α * (φ b ^ W.shift n - 1) - φ (initial a b (W.shift n)) = 0 := by
  have hw : 1 < InfinitePlace.mk φ b := by
    change 1 < ‖φ b‖
    rwa [hφ]
  have hr : ∃ᶠ n in atTop, p.active W b n ∧
      c none * b ^ W.shift n + c (some none) + c (pivot p.J) * initial a b (W.shift n) +
        ∑ i : p.J, c (slot i) * term W b n i = 0 := by
    refine hf.mono fun n h => ⟨h.1, ?_⟩
    rw [point, extend_relation] at h
    exact h.2
  have hz : (fun i => c (slot i)) = 0 :=
    split_relation W ha (InfinitePlace.mk φ) hw
      (A := c none) (B := c (some none)) (C := c (pivot p.J))
      (hr.mono fun _ h => ⟨p.retained W h.1, h.2⟩)
  have he : Tendsto (fun n => α * (φ b ^ W.shift n - 1) - φ (initial a b (W.shift n)))
      atTop (𝓝 0) := by
    simp only [map_initial, hφ]
    exact W.core_error_tendsto_zero hB hβ hα
  refine eliminate φ W.shift_tendsto hw he hc hz (hr.mono fun n h => ⟨h.1, ?_⟩)
  have hzero (i : p.J) : c (slot i) = 0 := congrFun hz i
  simpa only [hzero, zero_mul, sum_const_zero, add_zero] using h.2

theorem exclude_relation (ha : Digits a D) (hβ : 1 < ‖β‖) (φ : K →+* ℂ) (hφ : φ b = β)
    {c : p.J → K} (hc : c ≠ 0)
    (hf : ∃ᶠ n in atTop, p.active W b n ∧ ∑ i, c i * p.blocks W b n i = 0) :
    False := by
  have hw : 1 < InfinitePlace.mk φ b := by
    change 1 < ‖φ b‖
    rwa [hφ]
  apply hc
  refine split_relation W ha (InfinitePlace.mk φ) hw (A := 0) (B := 0) (C := 0)
    (hf.mono fun n h => ⟨p.retained W h.1, ?_⟩)
  simpa only [blocks, zero_mul, zero_add] using h.2

end Selection

end

end Papers.periodic_ar_algebraic_transcendence.FixedBase

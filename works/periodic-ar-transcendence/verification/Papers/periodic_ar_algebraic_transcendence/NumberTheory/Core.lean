/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination

/-!
# Coordinates, linear forms, and elimination of the prefix

The first three coordinates are the base power, one, and the normalized prefix.
The fourth group is indexed by the actual support. The limiting argument below
uses both the growing base powers and the vanishing discrepancy at the first gap.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence.FixedBase

public section

open Finset

open Filter Module
open scoped Topology

variable {K F ι : Type*} [Field K] [Field F]

/-- The three additional coordinates in the first application. -/
abbrev Index (ι : Type*) := Option (Option (Option ι))

/-- The coordinate of the prefix. -/
@[expose] def pivot (ι : Type*) : Index ι := some (some none)

/-- Inclusion of the block coordinates. -/
@[expose] def slot (i : ι) : Index ι := some (some (some i))

/-- Add the power, constant, and prefix coordinates to a vector of blocks. -/
@[expose] def extend (u z : K) (y : ι → K) : Index ι → K :=
  fun i => i.elim u fun j => j.elim 1 fun k => k.elim z y

/-- The first distinguished form. Its coefficient at the prefix is minus one. -/
@[expose] def firstForm [Fintype ι] (α : F) : Dual F (Index ι → F) :=
  α • ((LinearMap.proj none : Dual F (Index ι → F)) - LinearMap.proj (some none)) -
    LinearMap.proj (pivot ι) -
    ∑ i : ι, LinearMap.proj (slot i)

/-- The second distinguished form is the sum of all retained blocks. -/
@[expose] def totalForm [Fintype ι] : Dual F (ι → F) := ∑ i : ι, LinearMap.proj i

theorem first_pivot [Fintype ι] [DecidableEq ι] (α : F) :
    firstForm α (Pi.single (pivot ι) 1) ≠ 0 := by
  simp [firstForm, pivot, slot, LinearMap.sum_apply]

theorem total_pivot [Fintype ι] [DecidableEq ι] (k : ι) :
    totalForm (Pi.single k (1 : F)) ≠ 0 := by
  simp [totalForm, LinearMap.sum_apply, Pi.single_apply]

theorem first_value [Fintype ι] [Algebra K F] (ψ : F →+* ℂ) (φ : K →+* ℂ)
    (hφ : ∀ x, ψ (algebraMap K F x) = φ x) (α : F) (u z : K) (y : ι → K) :
    ψ (firstForm α (fun i => algebraMap K F (extend u z y i))) =
      ψ α * (φ u - 1) - φ z - ∑ i, φ (y i) := by
  simp [firstForm, extend, slot, pivot, LinearMap.sum_apply, hφ]

theorem total_value [Fintype ι] [Algebra K F] (ψ : F →+* ℂ) (φ : K →+* ℂ)
    (hφ : ∀ x, ψ (algebraMap K F x) = φ x) (y : ι → K) :
    ψ (totalForm (fun i => algebraMap K F (y i))) = ∑ i, φ (y i) := by
  simp [totalForm, LinearMap.sum_apply, hφ]

theorem extend_relation [Fintype ι] (c : Index ι → K) (u z : K) (y : ι → K) :
    ∑ i, c i * extend u z y i =
      c none * u + c (some none) + c (pivot ι) * z + ∑ i, c (slot i) * y i := by
  simp [Fintype.sum_option, extend, pivot, slot, add_assoc]

theorem extend_ne_zero (u z : K) (y : ι → K) : extend u z y ≠ 0 :=
  fun h => one_ne_zero (α := K) (congrFun h (some none))

/-- Divide the frequent core relation by the growing power, then use the
unscaled relation. Both limits retain the same predicate. -/
theorem core_limit {s : ℕ → ℕ} {p : ℕ → Prop} {z : ℕ → ℂ} {β α A B C : ℂ}
    (hs : Tendsto s atTop atTop) (hβ : 1 < ‖β‖)
    (ht : Tendsto (fun n => α * (β ^ s n - 1) - z n) atTop (𝓝 0))
    (hf : ∃ᶠ n in atTop, p n ∧ A * β ^ s n + B + C * z n = 0) :
    A + C * α = 0 ∧ B - C * α = 0 := by
  have hb : β ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hβ)
  let u (n : ℕ) := C * (α * (β ^ s n - 1) - z n)
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u] using ht.const_mul C
  have hi : Tendsto (fun n => (β ^ s n)⁻¹) atTop (𝓝 0) := by
    have hi' : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hβ
    simpa [Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hi').comp hs
  have he : ∃ᶠ n in atTop, (A + C * α) * β ^ s n + (B - C * α) = u n := by
    refine hf.mono fun n hn => ?_
    unfold u
    linear_combination hn.2
  have hA : A + C * α = 0 := by
    have hlim := (hu.sub_const (B - C * α)).mul hi
    rw [mul_zero] at hlim
    refine tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hlim (he.mono fun n h => ?_)
    rw [← h, add_sub_cancel_right, mul_inv_cancel_right₀ (pow_ne_zero _ hb)]
  exact ⟨hA, tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds hu
    (he.mono fun n h => by simpa only [hA, zero_mul, zero_add] using h)⟩

/-- The prefix coefficient is forced to be nonzero and the core disappears
identically at each index of the surviving relation. -/
theorem eliminate {s : ℕ → ℕ} {p : ℕ → Prop} {z : ℕ → K} {α : ℂ}
    {b : K} (φ : K →+* ℂ) (hs : Tendsto s atTop atTop) (hβ : 1 < ‖φ b‖)
    (ht : Tendsto (fun n => α * (φ b ^ s n - 1) - φ (z n)) atTop (𝓝 0))
    {c : Index ι → K} (hc : c ≠ 0) (hslot : (fun i => c (slot i)) = 0)
    (hf : ∃ᶠ n in atTop, p n ∧
      c none * b ^ s n + c (some none) + c (pivot ι) * z n = 0) :
    (∃ x : K, φ x = α) ∧ ∃ᶠ n in atTop, p n ∧ α * (φ b ^ s n - 1) - φ (z n) = 0 := by
  have hm : ∃ᶠ n in atTop, p n ∧
      φ (c none) * φ b ^ s n + φ (c (some none)) + φ (c (pivot ι)) * φ (z n) = 0 := by
    refine hf.mono fun n h => ⟨h.1, ?_⟩
    simpa using congrArg φ h.2
  obtain ⟨hA, hB⟩ := core_limit hs hβ ht hm
  have hC : φ (c (pivot ι)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at hA
    rw [h0, zero_mul, sub_zero] at hB
    apply hc
    funext i
    rcases i with _ | (_ | (_ | i))
    · exact (map_eq_zero_iff φ φ.injective).mp hA
    · exact (map_eq_zero_iff φ φ.injective).mp hB
    · exact (map_eq_zero_iff φ φ.injective).mp h0
    · exact congrFun hslot i
  refine ⟨⟨-c none / c (pivot ι), ?_⟩, hm.mono fun n h => ⟨h.1, ?_⟩⟩
  · rw [map_div₀, map_neg, div_eq_iff hC]
    linear_combination -hA
  · apply (mul_eq_zero.mp (show φ (c (pivot ι)) *
        (α * (φ b ^ s n - 1) - φ (z n)) = 0 from ?_)).resolve_left hC
    linear_combination φ b ^ s n * hA + hB - h.2

end

end Papers.periodic_ar_algebraic_transcendence.FixedBase

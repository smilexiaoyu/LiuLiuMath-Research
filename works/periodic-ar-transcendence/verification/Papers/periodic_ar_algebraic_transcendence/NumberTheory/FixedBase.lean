/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.NumberTheory.FixedBaseTarget
import Papers.periodic_ar_algebraic_transcendence.NumberTheory.AffineSubspace
import Papers.periodic_ar_algebraic_transcendence.NumberTheory.Relations
import Papers.periodic_ar_algebraic_transcendence.NumberTheory.SmallForms
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Fixed-base transcendence for sparse discrepancies

This proves the criterion of §6. All witnesses, the finite prefix, and the common
frequent set are chosen after the base is fixed. The normalized and unshifted series
are related by multiplication by the nonzero algebraic base.
-/

noncomputable section

namespace Papers.periodic_ar_algebraic_transcendence

public section

open Filter NumberField IntermediateField Real FixedBase
open scoped IntermediateField

namespace FixedBase

private theorem contradiction_of_algebraic {K F : Type*} [Field K] [Field F]
    [NumberField K] [NumberField F] [Algebra K F] [Algebra.IsAlgebraic K F]
    {a : ℕ → ℤ} {B : ℕ} (hB : ∀ i, |a i| ≤ (B : ℤ))
    (φ : K →+* ℂ) (ψ : F →+* ℂ) (hψ : ∀ x, ψ (algebraMap K F x) = φ x)
    (b : K) (u : F) (hβ : 1 < ‖φ b‖)
    (hα : HasSum (fun i : ℕ => (a i : ℂ) / φ b ^ (i + 1)) (ψ u))
    (hw : ∀ η : ℝ, 0 < η → Nonempty (SparseMismatchWitness a (φ b) η)) : False := by
  have hb : b ≠ 0 := by
    intro h
    rw [h, map_zero, norm_zero] at hβ
    exact (not_lt.mpr zero_le_one) hβ
  obtain ⟨D, ha⟩ := exists_digits ⟨B, hB⟩
  obtain ⟨q⟩ := control_exists hb D
  let r := log ‖φ b‖ / 4
  have hr : 0 < r := div_pos (log_pos hβ) (by norm_num)
  have hrβ : 4 * r = log ‖φ b‖ := by unfold r; ring
  let η := min (1 / 4) (r / (2 * q.rate))
  have hε : 0 < r / (2 * q.rate) := div_pos hr (by linarith [q.rate_pos])
  have hη : 0 < η := lt_min (by norm_num) hε
  have hηr : q.rate * η ≤ r := by
    have h := (le_div_iff₀ (show 0 < 2 * q.rate by linarith [q.rate_pos])).mp
      (show η ≤ r / (2 * q.rate) from min_le_right _ _)
    linarith
  obtain ⟨W⟩ := hw η hη
  obtain ⟨p, hp, he⟩ := select W q φ rfl hr hηr
  have hsize : 2 ≤ Fintype.card (Index p.J) := by
    simp only [Index, Fintype.card_option]
    omega
  obtain ⟨c, hc, hfirst⟩ := affine_relation hsize φ ψ hψ q.S (pivot p.J)
    (firstForm u) (first_pivot u) hε (x := p.point W b) hp
    (fun n _ => p.point_ne W b n) (p.point_integral W q)
    (p.first_estimate W q φ ψ u ha hB hβ rfl hψ hα hr hrβ he)
  obtain ⟨_, hzero⟩ := p.remove_prefix W ha hB hβ φ rfl hα hc hfirst
  have hdim : 2 ≤ Fintype.card p.J := by simpa only [Fintype.card_coe] using p.card
  obtain ⟨d, hd, hsecond⟩ := affine_relation hdim φ ψ hψ q.S p.k
    totalForm (total_pivot p.k) hε (x := p.blocks W b) hzero
    (fun _ h => p.blocks_ne W h.1) (p.blocks_integral W q)
    (p.second_estimate W q φ ψ u ha hB hβ rfl hψ hα hr hrβ he)
  exact p.exclude_relation W ha hβ φ rfl hd (hsecond.mono fun _ h => ⟨h.1.1, h.2⟩)

end FixedBase

/-- The fixed-base criterion, in the normalized convention of the main theorem. -/
theorem fixedBaseTranscendence : FixedBaseTranscendenceStatement := by
  intro a hbounded β hβalg hβ hw
  obtain ⟨B, hB⟩ := hbounded
  let α := ∑' i : ℕ, (a i : ℂ) / β ^ (i + 1)
  have hsum : HasSum (fun i : ℕ => (a i : ℂ) / β ^ (i + 1)) α := integer_series_hasSum hB hβ
  refine ⟨α, hsum, ?_⟩
  intro hα
  let K := ℚ⟮β⟯
  let b : K := ⟨β, mem_adjoin_simple_self ℚ β⟩
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hβalg.isIntegral
  have : NumberField K := {}
  let F := K⟮α⟯
  let u : F := ⟨α, mem_adjoin_simple_self K α⟩
  have : FiniteDimensional K F :=
    IntermediateField.adjoin.finiteDimensional (hα.tower_top K).isIntegral
  have : FiniteDimensional ℚ F := FiniteDimensional.trans ℚ K F
  have : NumberField F := {}
  have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
  exact FixedBase.contradiction_of_algebraic hB (algebraMap K ℂ) (algebraMap F ℂ)
    (fun x => (IsScalarTower.algebraMap_apply K F ℂ x).symm) b u hβ hsum hw

private theorem mul_normalized_digit {β : ℂ} (hb : β ≠ 0) (z : ℤ) (i : ℕ) :
    β * ((z : ℂ) / β ^ (i + 1)) = (z : ℂ) / β ^ i := by
  rw [pow_succ]
  field_simp

/-- Scaling the normalized block to the convention in §6 multiplies it by the base. -/
theorem mul_mismatchBlock (a : ℕ → ℤ) {β : ℂ} (hb : β ≠ 0) (s l h : ℕ) :
    β * mismatchBlock a β s l h =
      ∑ i ∈ Finset.Icc l h, ((a (s + i) - a i : ℤ) : ℂ) / β ^ i := by
  simp only [mismatchBlock, Finset.mul_sum, mul_normalized_digit hb]

/-- A surviving interval is unchanged by the normalization, at each individual index. -/
theorem mismatchBlock_ne_zero_iff_unshifted (a : ℕ → ℤ) {β : ℂ} (hb : β ≠ 0)
    (s l h : ℕ) :
    mismatchBlock a β s l h ≠ 0 ↔
      ∑ i ∈ Finset.Icc l h, ((a (s + i) - a i : ℤ) : ℂ) / β ^ i ≠ 0 := by
  rw [← mul_mismatchBlock a hb]
  exact ⟨mul_ne_zero hb, fun h h' => h (by rw [h', mul_zero])⟩

/-- The criterion in the unshifted convention used for the series in §6. -/
theorem fixedBase_unshifted (a : ℕ → ℤ) (hB : ∃ B : ℕ, ∀ i, |a i| ≤ (B : ℤ))
    (β : ℂ) (halg : IsAlgebraic ℚ β) (hβ : 1 < ‖β‖)
    (hw : ∀ η : ℝ, 0 < η → Nonempty (SparseMismatchWitness a β η)) :
    ∃ ξ : ℂ, HasSum (fun i : ℕ => (a i : ℂ) / β ^ i) ξ ∧ Transcendental ℚ ξ := by
  have hb := norm_pos_iff.mp (zero_lt_one.trans hβ)
  obtain ⟨α, hα, ht⟩ := fixedBaseTranscendence a hB β halg hβ hw
  refine ⟨β * α, ?_, ?_⟩
  · simpa only [mul_normalized_digit hb] using hα.mul_left β
  · intro h
    exact ht (by simpa [← mul_assoc, hb] using halg.inv.mul h)

end

end Papers.periodic_ar_algebraic_transcendence

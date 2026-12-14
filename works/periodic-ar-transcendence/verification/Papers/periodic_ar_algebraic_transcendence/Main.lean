/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Target
import Papers.periodic_ar_algebraic_transcendence.Sparse.Witness
import Papers.periodic_ar_algebraic_transcendence.NumberTheory.FixedBase

/-!
# Transcendence of the periodic Arnoux–Rauzy series

For the fixed algebraic base, the combinatorial construction supplies
a witness at each positive density. The normalized series in the
fixed-base theorem is exactly the series with integer exponents here.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

universe u

/-- Theorem 1.1 for every finite alphabet and every nonconstant integer coding. -/
theorem periodic_ar_transcendence : MainStatement.{u} := by
  intro A _ _ hcard a tail hcov w hw d hd β halg hβ
  refine ⟨abs_summable d w hβ, ?_⟩
  have hbounded : ∃ B : ℕ, ∀ i, |(d ∘ w) i| ≤ (B : ℤ) := by
    refine ⟨Finset.univ.sup (fun b ↦ (d b).natAbs), ?_⟩
    intro i
    have h := Finset.le_sup (f := fun b ↦ (d b).natAbs) (Finset.mem_univ (w i))
    simpa only [Function.comp_apply, Int.natCast_natAbs] using (Int.ofNat_le.mpr h)
  obtain ⟨α, hsum, ht⟩ := fixedBaseTranscendence (d ∘ w) hbounded β halg hβ
    (fun _ hη ↦ ar_sparseMismatchWitness hcard hcov hw hd hβ hη)
  rw [← hsum.tsum_eq] at ht
  simpa only [Function.comp_apply, zpow_neg, zpow_natCast, div_eq_mul_inv] using ht

end

end Papers.periodic_ar_algebraic_transcendence

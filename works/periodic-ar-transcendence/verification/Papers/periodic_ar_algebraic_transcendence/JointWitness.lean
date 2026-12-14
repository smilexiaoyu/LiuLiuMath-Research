/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import Papers.periodic_ar_algebraic_transcendence.Target
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# A joint nondegenerate instance of the exact main hypotheses

The previously requested regression period `012`, merged coding `(0,0,1)`,
and nonreal base `1+i` occur together. This theorem checks the actual infinite
prefix-limit carrier and convergence. It does not assert the main
transcendence conclusion, which is proved in Main using actual sparse intervals.
-/

namespace Papers.periodic_ar_algebraic_transcendence

public section

/-- The merged coding already used in the regression suite. -/
@[expose] def jointCoding (i : Fin 3) : ℤ := if i = 2 then 1 else 0

/-- The main domain is inhabited with a noninjective coding, a genuinely
nonconstant coded infinite word, and a nonreal algebraic base of norm greater
than one. This is a joint witness, not a substitute for the main theorem. -/
theorem main_hypotheses_joint_witness :
    ∃ u : ℕ → Fin 3,
      IsLimitWord [0, 1, 2] 0 u ∧ Nonconstant jointCoding ∧
      ¬ Function.Injective jointCoding ∧
      IsAlgebraic ℚ (1 + Complex.I) ∧ 1 < ‖1 + Complex.I‖ ∧
      (1 + Complex.I).im ≠ 0 ∧
      (∃ i j, jointCoding (u i) ≠ jointCoding (u j)) ∧
      Summable (fun j : ℕ =>
        ‖(jointCoding (u j) : ℂ) * (1 + Complex.I) ^ (-((j + 1 : ℕ) : ℤ))‖) := by
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hcov : ∀ b : Fin 3, b ∈ (0 :: [1, 2] : List (Fin 3)) := by
    intro b
    fin_cases b <;> simp
  obtain ⟨u, hu, _⟩ := existsUnique_limitWord hcard hcov
  have hd : Nonconstant jointCoding := by
    refine ⟨0, 2, ?_⟩
    norm_num [jointCoding]
  have hnotinj : ¬ Function.Injective jointCoding := by
    intro h
    have h01 := h (a₁ := 0) (a₂ := 1) (by decide)
    exact (by decide : (0 : Fin 3) ≠ 1) h01
  have halg : IsAlgebraic ℚ (1 + Complex.I) := by
    obtain ⟨p, hp, he⟩ := isIntegral_one.add (Complex.isIntegral_I ℚ)
    exact ⟨p, hp.ne_zero, he⟩
  have hsq : ‖1 + Complex.I‖ ^ 2 = (2 : ℝ) := by
    norm_num [Complex.sq_norm, Complex.normSq_apply]
  have hnorm : 1 < ‖1 + Complex.I‖ := by
    nlinarith [norm_nonneg (1 + Complex.I)]
  have hcalc : morphism ([0, 1, 2] : List (Fin 3)) [0] = [0, 1, 0, 2, 0, 1, 0] := by
    decide
  have hp := hu 1
  rw [Function.iterate_one, hcalc] at hp
  have hu0 : u 0 = 0 := by simpa using hp 0 (by decide)
  have hu3 : u 3 = 2 := by simpa using hp 3 (by decide)
  refine ⟨u, hu, hd, hnotinj, halg, hnorm, ?_, ?_, abs_summable jointCoding u hnorm⟩
  · simp
  · refine ⟨0, 3, ?_⟩
    rw [hu0, hu3]
    norm_num [jointCoding]

end

end Papers.periodic_ar_algebraic_transcendence

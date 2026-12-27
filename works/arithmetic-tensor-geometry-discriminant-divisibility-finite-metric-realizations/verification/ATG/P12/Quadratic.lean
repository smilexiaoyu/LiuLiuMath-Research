/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import ATG.P12.Model
public import ATG.PowBetween
public import ATG.GeoDistance

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Discriminant divisibility and the prime exponent formula

The original LOCAL proofs are ported to the module system.
`quad ℤ m` is the coefficient tensor of multiplication in the basis `(1, u)`
with `u * u = m + u`. Boolean indices `false`, `true` mean `1`, `u`.
-/

public section
open scoped BigOperators
namespace ATG.P12

/-- The exact cross-quadratic criterion for arbitrary nonzero integer catalysts. -/
theorem quadratic_feas_iff {m n D : ℕ} (hD : 0 < D) :
    Feas D (quad ℤ m) (quad ℤ n) ↔
      (4 * m + 1 ∣ D ^ 3 * (4 * n + 1) ∧
        4 * n + 1 ∣ D ^ 6 * (4 * m + 1)) :=
  (qfeas_iff hD).symm.trans (quad_quad_iff hD)

theorem quadratic_exact_at_iff (m n : ℕ) (D : PositiveDenominator) :
    ExactAt D (quad ℤ m) (quad ℤ n) ↔
      (4 * m + 1 ∣ D.val ^ 3 * (4 * n + 1) ∧
        4 * n + 1 ∣ D.val ^ 6 * (4 * m + 1)) :=
  quadratic_feas_iff D.property

theorem quadratic_spectrum {m n D : ℕ} (hD : 0 < D) :
    Feas D (quad ℤ m) (quad ℤ n) ↔ quadDen m n ∣ D :=
  (qfeas_iff hD).symm.trans (quad_quad_all hD)

/-- Every positive multiple is feasible, and the generator is the least denominator. -/
theorem quadratic_least (m n : ℕ) :
    IsLeast {D : ℕ | 0 < D ∧ Feas D (quad ℤ m) (quad ℤ n)} (quadDen m n) := by
  refine ⟨⟨quadDen_pos m n, (quadratic_spectrum (quadDen_pos m n)).mpr dvd_rfl⟩, ?_⟩
  intro D hD
  exact Nat.le_of_dvd hD.1 ((quadratic_spectrum hD.1).mp hD.2)

/-- Common prime factors cancel before division and ceiling. -/
theorem reduced_disc_factorization {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (p : ℕ) :
    (reducedDisc s t).factorization p = s.factorization p - t.factorization p := by
  rw [reducedDisc, Nat.factorization_div (Nat.gcd_dvd_left s t),
    Nat.factorization_gcd hs.ne' ht.ne']
  change s.factorization p - min (s.factorization p) (t.factorization p) = _
  omega

/-- At a prime this is the exact prime valuation of the least denominator. -/
theorem quadratic_prime_exponent (m n p : ℕ) :
    (quadDen m n).factorization p =
      max (((4 * m + 1).factorization p - (4 * n + 1).factorization p + 2) / 3)
        (((4 * n + 1).factorization p - (4 * m + 1).factorization p + 5) / 6) := by
  obtain ⟨_, hS, hT, _⟩ := reduced_decomposition
    (show 0 < 4 * m + 1 by omega) (show 0 < 4 * n + 1 by omega)
  rw [quadDen, Nat.factorization_lcm
    (Nat.ceilRoot_ne_zero.mpr ⟨by decide, hS.ne'⟩)
    (Nat.ceilRoot_ne_zero.mpr ⟨by decide, hT.ne'⟩),
    Nat.factorization_ceilRoot, Nat.factorization_ceilRoot]
  change max (((reducedDisc (4 * m + 1) (4 * n + 1)).factorization p + 3 - 1) / 3)
    (((reducedDisc (4 * n + 1) (4 * m + 1)).factorization p + 6 - 1) / 6) = _
  rw [reduced_disc_factorization (by omega) (by omega),
    reduced_disc_factorization (by omega) (by omega)]
  congr 1

/-- No factor of two occurs in the least denominator. -/
theorem quadratic_exponent_two (m n : ℕ) : (quadDen m n).factorization 2 = 0 := by
  have hm : ¬ 2 ∣ 4 * m + 1 := by omega
  have hn : ¬ 2 ∣ 4 * n + 1 := by omega
  rw [quadratic_prime_exponent, Nat.factorization_eq_zero_of_not_dvd hm,
    Nat.factorization_eq_zero_of_not_dvd hn]
  decide

/-- An exact directional asymmetry, stated directly in the integer model. -/
theorem quadratic_asymmetry :
    Feas 9 (quad ℤ 20) (quad ℤ 0) ∧
      ¬ Feas 3 (quad ℤ 20) (quad ℤ 0) ∧
      Feas 3 (quad ℤ 0) (quad ℤ 20) ∧
      ¬ Feas 1 (quad ℤ 0) (quad ℤ 20) := by
  simp only [quadratic_feas_iff (by decide : 0 < 9),
    quadratic_feas_iff (by decide : 0 < 3),
    quadratic_feas_iff (by decide : 0 < 1)]
  decide

theorem quadratic_cost (m n : ℕ) :
    let X := mapT (Int.castRingHom ℚ) (quad ℤ m)
    let Y := mapT (Int.castRingHom ℚ) (quad ℤ n)
    directedD X Y = (quadDen m n : WithTop ℕ) ∧
      directedDist X Y = (Real.logb 2 (quadDen m n) : WithTop ℝ) := by
  dsimp only
  have h : IsLeast (feasibleDenominators
      (mapT (Int.castRingHom ℚ) (quad ℤ m))
      (mapT (Int.castRingHom ℚ) (quad ℤ n))) (quadDen m n) := by
    refine ⟨⟨quadDen_pos m n, ?_⟩, ?_⟩
    · exact (integer_rational_iff (quadDen_pos m n) _ _).mp (quadratic_least m n).1.2
    · intro D hD
      exact (quadratic_least m n).2
        ⟨hD.1, (integer_rational_iff hD.1 _ _).mpr hD.2⟩
  exact ⟨directedD_of_isLeast h, directedDist_of_isLeast h⟩

/-- The prime product has finite support, including when the least denominator is one. -/
theorem quadratic_den_prime_product (m n : ℕ) :
    quadDen m n = ∏ p ∈ (quadDen m n).primeFactors,
      p ^ max (((4 * m + 1).factorization p - (4 * n + 1).factorization p + 2) / 3)
        (((4 * n + 1).factorization p - (4 * m + 1).factorization p + 5) / 6) := by
  calc
    quadDen m n = (quadDen m n).factorization.prod (· ^ ·) :=
      (Nat.prod_factorization_pow_eq_self (quadDen_pos m n).ne').symm
    _ = _ := by
      change (∏ p ∈ (quadDen m n).primeFactors, p ^ (quadDen m n).factorization p) = _
      simp_rw [quadratic_prime_exponent]

/-- The logarithmic resource cost is the finite sum of its prime contributions. -/
theorem quadratic_cost_prime_sum (m n : ℕ) :
    directedDist (mapT (Int.castRingHom ℚ) (quad ℤ m))
      (mapT (Int.castRingHom ℚ) (quad ℤ n)) =
        ((∑ p ∈ (quadDen m n).primeFactors,
          (↑(max
            (((4 * m + 1).factorization p - (4 * n + 1).factorization p + 2) / 3)
            (((4 * n + 1).factorization p - (4 * m + 1).factorization p + 5) / 6)) : ℝ) *
              Real.logb 2 (p : ℝ) : ℝ) : WithTop ℝ) := by
  rw [(quadratic_cost m n).2]
  congr 1
  rw [Real.logb_nat_eq_sum_factorization]
  change (∑ p ∈ (quadDen m n).primeFactors,
    ((quadDen m n).factorization p : ℝ) * Real.logb 2 (p : ℝ)) = _
  simp_rw [quadratic_prime_exponent]

end ATG.P12

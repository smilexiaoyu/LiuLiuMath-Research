/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import P1Edition
import P1PlacesAbove

set_option warningAsError true

/-!
# One mathematical entry point and the concrete quadratic place descent

The first implication accepts any doubled permutation with the necessary P0
inequalities. The second verifies their existence for our specialization by
the rational matching, then applies the first implication. The general P0
equivalence for multiplication tensors is not needed by either proof.
-/

namespace ATG.P1
open ATG.Tran QuadraticReduction IsDedekindDomain NumberField Finset

variable {I Z : Type}

/-- The raw good-place test in the actual degree-two field. The order may be
nonmaximal. The places themselves are those of its ring of integers. -/
def QuadraticGoodWalks (N : ℕ) (hn : 0 < N) (u v : I → ℕ) (D : ℕ)
    (τ : Equiv.Perm ((I × Z) × Bool)) : Prop :=
  let _ : Fact (¬ IsSquare (QuadraticAlgebra.discr ((N : ℚ) ^ 2) 1)) :=
    ⟨number_algebra_discriminant_not_square N hn⟩
  let _ : NumberField (NumberAlgebra N) := NumberField.of_module_finite ℚ _
  ∀ (p : ℕ) (hp : p.Prime), ¬p ∣ discriminant N →
    ∀ w : HeightOneSpectrum (𝓞 (NumberAlgebra N)),
      w.asIdeal.LiesOver (rationalPrimePlace p hp).asIdeal →
        ∀ z l, graphPathEnd (doubleGraphStep τ) z l = z →
          graphPathWeight (doubleGraphStep τ) (doubleGraphWeight τ
            (placeWeight (w.valuation (NumberAlgebra N)) u v D)) z l ≤ 0

variable [Fintype I]

/-- From the necessary good-place test to the single integer matching.
There is no hypothesis of a supplied valuation, or of H₀ dividing D. -/
theorem quadratic_good_descent [Finite Z] {u v : I → ℕ} {D : ℕ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hd : 0 < D)
    (τ : Equiv.Perm ((I × Z) × Bool))
    (good : QuadraticGoodWalks (∏ i, u i) (prod_pos fun i _ => hu i) u v D τ) :
    ∃ (σ : Equiv.Perm (I × Z)) (c : Z → ℕ),
      (∀ x, ∃ b : Bool, (τ (x, b)).1 = σ x) ∧ (∀ z, 0 < c z) ∧
      (∀ z, (c z).primeFactors ⊆ (∏ i, u i).primeFactors) ∧
      ∀ z i, u i * c z ∣ D ^ 3 * v (σ (i, z)).1 * c (σ (i, z)).2 := by
  let N := ∏ i, u i
  have hn : 0 < N := prod_pos fun i _ => hu i
  let _ : Fact (¬ IsSquare (QuadraticAlgebra.discr ((N : ℚ) ^ 2) 1)) :=
    ⟨number_algebra_discriminant_not_square N hn⟩
  let _ : NumberField (NumberAlgebra N) := NumberField.of_module_finite ℚ _
  apply divisibility_of_place_walks (F := NumberAlgebra N) u v D hu hv hd τ
  intro p hp hg
  obtain ⟨w, hw, above, _⟩ := quadratic_place N hn p hp
  exact ⟨w.valuation (NumberAlgebra N), above, good p hp hg w hw⟩

/-- An original integer witness, the actual order extension, one doubled
permutation at every good place, its Hall submatching and its positive contents. -/
theorem quadratic_matching_for_witness [DecidableEq I] {i j k : Type}
    [Fintype i] [Fintype j] [Fintype k] {D : ℕ} {u v : I → ℕ} (hd : 0 < D)
    (hu : ∀ a, 0 < u a) (hv : ∀ a, 0 < v a) {K : i → j → k → ℤ} (hK : K ≠ 0)
    (A : Matrix (I × i) (I × i) ℤ) (B : Matrix (I × j) (I × j) ℤ)
    (C : Matrix (I × k) (I × k) ℤ)
    (e : act A B C (kron (diagN u) K) = scaleT ((D : ℤ) ^ 3) (kron (diagN v) K)) :
    let N := ∏ a, u a
    let T := orderMultiplication N
    act (extendFactorMatrix Bool A) (extendFactorMatrix Bool B) (extendFactorMatrix Bool C)
      (kron (kron (diagN u) T) K) = scaleT ((D : ℤ) ^ 3) (kron (kron (diagN v) T) K) ∧
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (τ : Equiv.Perm ((I × S) × Bool))
      (σ : Equiv.Perm (I × S)) (c : S → ℕ),
      Fintype.card S ≤ Module.finrank ℚ (supp₁ (mapT (Int.castRingHom ℚ) K)) ∧
      Fintype.card S ≤ Module.finrank ℚ (supp₂ (mapT (Int.castRingHom ℚ) K)) ∧
      Fintype.card S ≤ Module.finrank ℚ (supp₃ (mapT (Int.castRingHom ℚ) K)) ∧
      QuadraticGoodWalks N (prod_pos fun a _ => hu a) u v D τ ∧
      (∀ x, ∃ b : Bool, (τ (x, b)).1 = σ x) ∧ (∀ z, 0 < c z) ∧
      (∀ z, (c z).primeFactors ⊆ N.primeFactors) ∧
      ∀ z a, u a * c z ∣ D ^ 3 * v (σ (a, z)).1 * c (σ (a, z)).2 := by
  intro N T
  obtain ⟨ext, S, fs, ns, τ, h₁, h₂, h₃, cycles⟩ :=
    quadratic_witness_cycles hd hu hv hK A B C e
  have hn : 0 < N := prod_pos fun a _ => hu a
  have good : QuadraticGoodWalks N hn u v D τ := by
    unfold QuadraticGoodWalks
    intro nonsquare nf p hp _ w hw
    let _ : w.asIdeal.LiesOver (rationalPrimePlace p hp).asIdeal := hw
    have pos : 0 < w.asIdeal.ramificationIdx ℤ :=
      Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal (rationalPrimePlace p hp).ne_bot
    have above : 0 < integerOrder (w.valuation (NumberAlgebra N)) (p : NumberAlgebra N) := by
      rw [prime_order_eq_ramification p hp w]
      exact_mod_cast pos
    exact cycles (NumberAlgebra N) p hp (w.valuation (NumberAlgebra N)) above
  let _ := fs
  obtain ⟨σ, c, rest⟩ := quadratic_good_descent hu hv hd τ good
  exact ⟨ext, S, fs, ns, τ, σ, c, h₁, h₂, h₃, good, rest⟩

end ATG.P1


import RBVariance

open scoped BigOperators
namespace RationalBase

noncomputable def finiteNormSq {X : Type*} [Fintype X] (w : X → ℝ) (f : X → ℂ) : ℝ :=
  ∑ x, w x * Complex.normSq (f x)

private theorem distinct_pair_le_total {W : Type*} [Fintype W]
    (a b : W) (hne : a ≠ b) (F : W → ℝ) (hF : ∀ j, 0 ≤ F j) :
    F a+F b≤∑ j,F j := by
  classical
  calc
    _ = ∑ j ∈ ({a,b} : Finset W),F j := by simp [hne]
    _ ≤ ∑ j,F j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => hF j)

/-- Each coalescing phase comparison is integrated against the minimum
weight of the two translated endpoints. The integration is a finite sum. -/
theorem finite_translated_gap {X W : Type*} [Fintype X] [Fintype W]
    (w v : X → ℝ) (τ : X ≃ X) (f : X → ℂ) (Z : W → X → ℂ)
    (a a' b b' : W) (hane : a ≠ a') (hbne : b ≠ b') (ξ η : ℂ) (d : ℝ)
    (hw : ∀ x, 0≤w x) (hv : ∀ x, 0≤v x)
    (hva : ∀ x, v x≤w x) (hvb : ∀ x, v x≤w (τ x))
    (hξ : Complex.normSq ξ=1) (hη : Complex.normSq η=1)
    (ha : ∀ x, Z a' (τ x)=ξ*Z a x) (hb : ∀ x, Z b' (τ x)=η*Z b x)
    (hd : d≤Complex.normSq (ξ-η)) :
    d*finiteNormSq v f≤8*∑ j,finiteNormSq w (fun x => f x-Z j x) := by
  let E (j : W) := finiteNormSq w (fun x => f x-Z j x)
  have hn (j : W) : 0≤E j :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (Complex.normSq_nonneg _))
  have endpoint0 (j : W) :
      (∑ x, v x*Complex.normSq (f x-Z j x))≤E j := by
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_right (hva x) (Complex.normSq_nonneg _)
  have endpoint1 (j : W) :
      (∑ x, v x*Complex.normSq (f (τ x)-Z j (τ x)))≤E j := by
    calc
      _ ≤ ∑ x, w (τ x)*Complex.normSq (f (τ x)-Z j (τ x)) := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_right (hvb x) (Complex.normSq_nonneg _)
      _ = E j := τ.sum_comp (fun x => w x*Complex.normSq (f x-Z j x))
  have heq (x : X) :
      d*Complex.normSq (f x)≤
        4*(Complex.normSq (f x-Z a x)+Complex.normSq (f (τ x)-Z a' (τ x))+
           Complex.normSq (f x-Z b x)+Complex.normSq (f (τ x)-Z b' (τ x))) :=
    (mul_le_mul_of_nonneg_right hd (Complex.normSq_nonneg _)).trans
      (two_phase_loss _ _ _ _ _ _ _ _ hξ hη (ha x) (hb x))
  have hint : d*finiteNormSq v f≤4*(E a+E a'+E b+E b') := by
    unfold finiteNormSq
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ x, 4 * (v x*Complex.normSq (f x-Z a x)+
          v x*Complex.normSq (f (τ x)-Z a' (τ x)) + v x*Complex.normSq (f x-Z b x)+
          v x*Complex.normSq (f (τ x)-Z b' (τ x))) := by
        apply Finset.sum_le_sum
        intro x _
        have h := mul_le_mul_of_nonneg_left (heq x) (hv x)
        linarith only [h]
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib]
        linarith [endpoint0 a, endpoint1 a', endpoint0 b, endpoint1 b']
  have hp := distinct_pair_le_total a a' hane E hn
  have hq := distinct_pair_le_total b b' hbne E hn
  change _ ≤ 8*∑ j,E j
  linarith only [hint,hp,hq]

/-- Summing the translated comparisons and the genuine overlap inequality
gives the global energy gap at each digit depth. -/
theorem combine_overlaps {X K : Type*} [Fintype X] [Fintype K]
    (f : X → ℂ) (w : X → ℝ) (v : K → X → ℝ) (c d R : ℝ)
    (hd : 0 ≤ d) (hover : ∀ x, c*w x ≤ ∑ k,v k x)
    (heach : ∀ k, d*finiteNormSq (v k) f ≤ 8*R) :
    d*c*finiteNormSq w f ≤ 8*(Fintype.card K:ℝ)*R := by
  have hsum : c*finiteNormSq w f≤∑ k,finiteNormSq (v k) f := by
    unfold finiteNormSq
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hover x) (Complex.normSq_nonneg _)
  rw [mul_assoc]
  calc
    _ ≤ d*∑ k, finiteNormSq (v k) f := mul_le_mul_of_nonneg_left hsum hd
    _ = ∑ k, d*finiteNormSq (v k) f := Finset.mul_sum _ _ _
    _ ≤ ∑ _k : K, 8*R := Finset.sum_le_sum (fun k _ => heach k)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; simp only [Finset.card_univ]; ring

#print axioms finite_translated_gap
#print axioms combine_overlaps

end RationalBase


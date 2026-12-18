import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace RationalBase

/-- A squared finite complex spread, with no norm-space or measure assumption. -/
theorem complex_weighted_variance {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∑ i, w i = 1) :
    let c : ℂ := ∑ i, (w i : ℂ)*z i
    (∑ i, w i*Complex.normSq (z i-c)) =
      (∑ i, w i*Complex.normSq (z i))-Complex.normSq c := by
  let c : ℂ := ∑ i, (w i : ℂ)*z i
  change (∑ i, w i*Complex.normSq (z i-c)) =
    (∑ i, w i*Complex.normSq (z i))-Complex.normSq c
  have hr : (∑ i, w i*(z i).re)=c.re := by
    simp [c, Complex.re_sum, Complex.mul_re]
  have hi : (∑ i, w i*(z i).im)=c.im := by
    simp [c, Complex.im_sum, Complex.mul_im]
  have hterm (i : ι) :
      w i*Complex.normSq (z i-c) =
        w i*Complex.normSq (z i)+w i*Complex.normSq c
          - (2*c.re)*(w i*(z i).re) - (2*c.im)*(w i*(z i).im) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hw, ← Finset.mul_sum, hr, ← Finset.mul_sum, hi]
  simp only [Complex.normSq_apply]
  ring

private theorem square_difference_le (u v : ℂ) :
    Complex.normSq (u-v) ≤ 2*(Complex.normSq u+Complex.normSq v) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (u.re+v.re), sq_nonneg (u.im+v.im)]

private theorem single_phase_error (f g a a' ξ : ℂ)
    (hξ : Complex.normSq ξ=1) (ha : a'=ξ*a) :
    Complex.normSq (g-ξ*f) ≤ 2*(Complex.normSq (f-a)+Complex.normSq (g-a')) := by
  have e : (g-a')-ξ*(f-a)=g-ξ*f := by rw [ha]; ring
  have he := square_difference_le (g-a') (ξ*(f-a))
  rw [e, Complex.normSq_mul, hξ, one_mul] at he
  simpa only [add_comm] using he

/-- The key local inequality: two coalesced paths at the same shift but with
distinct phases force variance. Every square is a complex squared modulus. -/
theorem two_phase_loss (f g a a' b b' ξ η : ℂ)
    (hξ : Complex.normSq ξ=1) (hη : Complex.normSq η=1)
    (ha : a'=ξ*a) (hb : b'=η*b) :
    Complex.normSq (ξ-η)*Complex.normSq f ≤
      4*(Complex.normSq (f-a)+Complex.normSq (g-a')+
         Complex.normSq (f-b)+Complex.normSq (g-b')) := by
  have h1 := single_phase_error f g a a' ξ hξ ha
  have h2 := single_phase_error f g b b' η hη hb
  have e : (g-η*f)-(g-ξ*f)=(ξ-η)*f := by ring
  have hh := square_difference_le (g-η*f) (g-ξ*f)
  rw [e, Complex.normSq_mul] at hh
  linarith

/-- Multiplying both candidate ratios by a common unit phase preserves their gap. -/
theorem common_twist_preserves_gap (r ξ η : ℂ) (hr : Complex.normSq r=1) :
    Complex.normSq (r*ξ-r*η)=Complex.normSq (ξ-η) := by
  rw [← mul_sub, Complex.normSq_mul, hr, one_mul]

#print axioms complex_weighted_variance
#print axioms two_phase_loss
#print axioms common_twist_preserves_gap

end RationalBase


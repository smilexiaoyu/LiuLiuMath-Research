import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RationalBase

theorem log_affine_lower (A t : ℝ) (hA : 0<A) (ht0 : 0≤t) (ht4 : t≤4) :
    (A/(1+4*A))*t ≤ Real.log (1+A*t) := by
  let K := 1+A*t
  have hK : 0<K := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (le_of_lt hA) ht0)
  have hV : 0<1+4*A := by linarith
  have hKV : K≤1+4*A := by dsimp [K]; nlinarith only [mul_le_mul_of_nonneg_left ht4 (le_of_lt hA)]
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hK)
  rw [Real.log_inv] at hlog
  have he : 1-K⁻¹=A*t/K := by
    dsimp [K]
    field_simp [show (1+A*t)≠0 from ne_of_gt hK]
    ring
  calc
    _ = A*t/(1+4*A) := by ring
    _ ≤ A*t/K := div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hA) ht0) hK hKV
    _ = 1-K⁻¹ := he.symm
    _ ≤ _ := by linarith only [hlog]

theorem log_bookkeeping (p D L : Nat) (hp : 1<p) (hD : 0<D) (hL : 0<L) :
    let m := Nat.log (p^(2*D)) L
    ((p^(D*m):Nat):ℝ)^2≤L ∧
      Real.log (L:ℝ) ≤ ((m:ℝ)+1)*(2*(D:ℝ)*Real.log (p:ℝ)) := by
  let m := Nat.log (p^(2*D)) L
  have h0 : 1<p^(2*D) := one_lt_pow₀ hp (by omega)
  have h1 := Nat.pow_log_le_self (p^(2*D)) (Nat.ne_of_gt hL)
  have h2 := Nat.lt_pow_succ_log_self h0 L
  change (p^(2*D))^m≤L at h1
  change L<(p^(2*D))^(m+1) at h2
  have E : ((p^(2*D))^m:Nat)=(p^(D*m))^2 := by
    rw [←pow_mul,←pow_mul]; congr 1; ring
  constructor
  · rw [E] at h1
    exact_mod_cast h1
  · have hh := Real.log_le_log (Nat.cast_pos.mpr hL)
      (by exact_mod_cast le_of_lt h2 : (L:ℝ)≤((p:ℝ)^(2*D))^(m+1))
    rw [Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_mul] at hh
    norm_num at hh
    exact hh

/-- Block gain becomes a power saving, with the exponent linear in the squared
phase gap all the way down to resonance. The constant is uniform in the gap. -/
theorem quantitative_from_blocks (p D L m : Nat) (A t H x : ℝ)
    (hp : 1<p) (hD : 0<D) (hL : 0<L) (hA : 0<A) (ht0 : 0≤t) (ht4 : t≤4)
    (hH : 0≤H) (hx : 0≤x)
    (hlogL : Real.log (L:ℝ) ≤ ((m:ℝ)+1)*(2*(D:ℝ)*Real.log (p:ℝ)))
    (hEnergy : (1+A*t)^m*x^2≤H^2) :
    let c := A/(1+4*A)/(4*(D:ℝ)*Real.log (p:ℝ))
    x≤H*(Real.exp (1/2)*(L:ℝ)^(-c*t)) := by
  let K := 1+A*t
  let B := A/(1+4*A)
  let U := 2*(D:ℝ)*Real.log (p:ℝ)
  let c := B/(2*U)
  have hU : 0<U := mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hD))
    (Real.log_pos (by exact_mod_cast hp))
  have hK : 0<K := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (le_of_lt hA) ht0)
  have hV : 0<1+4*A := by linarith
  have hB : 0<B := div_pos hA hV
  have hBt : B*t≤1 := by
    change A/(1+4*A)*t≤1
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hV).mpr (by nlinarith only [mul_le_mul_of_nonneg_left ht4 (le_of_lt hA)])
  have hlK := log_affine_lower A t hA ht0 ht4
  have hm : Real.log (L:ℝ)/U≤(m:ℝ)+1 := (div_le_iff₀ hU).mpr hlogL
  have hprev : x≤H*Real.exp (-(m:ℝ)*Real.log K/2) := by
    have hE : Real.exp ((m:ℝ)*Real.log K)=K^m := by rw [←Real.log_pow,Real.exp_log (pow_pos hK _)]
    have hq : x^2≤(H*Real.exp (-(m:ℝ)*Real.log K/2))^2 := by
      rw [mul_pow,←Real.exp_nat_mul]
      have ee : (2:ℝ)*(-((m:ℝ)*Real.log K)/2)=-((m:ℝ)*Real.log K) := by ring
      norm_num
      rw [ee,Real.exp_neg,hE,←div_eq_mul_inv]
      apply (le_div_iff₀ (pow_pos hK _)).mpr
      rw [mul_comm]
      exact hEnergy
    exact (sq_le_sq₀ hx (mul_nonneg hH (le_of_lt (Real.exp_pos _)))).mp hq
  have hdecay : -(m:ℝ)*Real.log K/2≤1/2 + Real.log (L:ℝ)*(-c*t) := by
    have h1 := mul_le_mul_of_nonneg_left hlK (Nat.cast_nonneg m)
    have h2 := mul_le_mul_of_nonneg_left hm (mul_nonneg (le_of_lt hB) ht0)
    have h3 : B*t*(Real.log (L:ℝ)/U)=-2*(Real.log (L:ℝ)*(-c*t)) := by
      unfold c
      ring
    rw [h3] at h2
    linarith only [h1,h2,hBt]
  refine hprev.trans (mul_le_mul_of_nonneg_left ?_ hH)
  rw [show A/(1+4*A)/(4*(D:ℝ)*Real.log (p:ℝ))=c by dsimp [c,B,U]; ring,
    Real.rpow_def_of_pos (Nat.cast_pos.mpr hL),←Real.exp_add]
  exact Real.exp_le_exp.mpr hdecay

#print axioms quantitative_from_blocks
end RationalBase

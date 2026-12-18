import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace RationalBase

noncomputable def primitiveFrequencyRoot (m : Nat) : ℂ :=
  Complex.exp ((((2*Real.pi/(m:ℝ):ℝ):ℂ))*Complex.I)

theorem primitiveFrequencyRoot_norm (m : Nat) : ‖primitiveFrequencyRoot m‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem primitiveFrequencyRoot_power (m j : Nat) :
    primitiveFrequencyRoot m^j=Complex.exp ((j:ℂ)*(2*Real.pi/(m:ℝ):ℝ)*Complex.I) := by
  unfold primitiveFrequencyRoot
  rw [← Complex.exp_nat_mul,←mul_assoc]

theorem primitiveFrequencyRoot_isPrimitive (m : Nat) (hm : 0<m) :
    IsPrimitiveRoot (primitiveFrequencyRoot m) m := by
  have hmc : (m:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hmr : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  constructor
  · rw [primitiveFrequencyRoot_power m m]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨1,?_⟩
    push_cast
    field_simp [hmc]
  · intro n h
    rw [primitiveFrequencyRoot_power m n] at h
    obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp h
    have hi := congrArg Complex.im hj
    change ((n:ℂ)*(((2*Real.pi/(m:ℝ):ℝ):ℂ))*Complex.I).im =
       ((j:ℂ)*(2*(Real.pi:ℂ)*Complex.I)).im at hi
    simp only [Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.natCast_re,Complex.natCast_im,Complex.intCast_re,Complex.intCast_im,
      Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_mul,zero_add,add_zero,sub_zero,mul_one] at hi
    have hid : (n:ℝ)*(2*Real.pi/(m:ℝ))=(j:ℝ)*(2*Real.pi) := by
      convert hi using 1
    have z : (n:ℝ)=(m:ℝ)*(j:ℝ) := by
      apply (mul_right_cancel₀ (show (2:ℝ)*Real.pi≠0 from mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)))
      calc
        _ = ((n:ℝ)*(2*Real.pi/(m:ℝ)))*(m:ℝ) := by field_simp
        _ = _ := by rw [hid]; ring
    have zj : 0≤j := by
      have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
      by_contra hneg
      have hjr : (j:ℝ)<0 := by exact_mod_cast not_le.mp hneg
      have he := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hm) hjr
      linarith only [he,z,hn]
    refine ⟨j.toNat,?_⟩
    have J : (j.toNat:ℝ)=(j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg zj
    exact_mod_cast (show (n:ℝ)=((m*j.toNat:Nat):ℝ) from by push_cast; rwa [J])

#print axioms primitiveFrequencyRoot_isPrimitive
end RationalBase

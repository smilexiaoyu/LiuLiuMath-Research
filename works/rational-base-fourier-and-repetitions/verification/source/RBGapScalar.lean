import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RationalBase

theorem normalize_block_loss (C u Q P g N N' R : ℝ)
    (hC : 0<C) (hp : 0<P) (hq : 0<Q)
    (eq : N'-N=P⁻¹*R) (glob : g^2/C^2*u*N≤8*Q*R) :
    (1+u/(C^2*(8*Q*P))*g^2)*N≤N' := by
  let K := 8*Q*P
  have hk : 0<K := mul_pos (mul_pos (by norm_num) hq) hp
  have hR : R=P*(N'-N) := by
    rw [eq,←mul_assoc,mul_inv_cancel₀ (ne_of_gt hp),one_mul]
  rw [hR,←mul_assoc] at glob
  change g^2/C^2*u*N≤K*(N'-N) at glob
  have gh : (g^2/C^2*u*N)/K≤N'-N :=
    (div_le_iff₀ hk).mpr (by rw [mul_comm _ K]; exact glob)
  have he : (g^2/C^2*u*N)/K=(u/(C^2*K)*g^2)*N := by
    have hc2 : C^2≠0 := pow_ne_zero _ (ne_of_gt hC)
    field_simp [hc2,ne_of_gt hk]
  rw [he] at gh
  change (1+u/(C^2*K)*g^2)*N≤N'
  rw [add_mul,one_mul]
  linarith only [gh]

end RationalBase

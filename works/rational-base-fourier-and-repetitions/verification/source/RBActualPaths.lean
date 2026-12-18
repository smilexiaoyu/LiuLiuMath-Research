import RBJointDigits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.CharZero

namespace RationalBase.Base

theorem digitSum_prefix_then_tail (b : Base) (d n : Nat) :
    b.digitSum n=(b.prefixDigits d n).sum+b.digitSum (b.parent d n) := by
  induction d generalizing n with
  | zero => simp [prefixDigits, parent]
  | succ d ih =>
    simp only [prefixDigits,parent,List.sum_cons]
    rw [b.digitSum_step n, ih (b.quotient n), Nat.add_assoc]

theorem terminating_cut_recovers_integer_sum (b : Base) (d n : Nat) (h : b.parent d n=0) :
    (b.prefixDigits d n).sum=b.digitSum n ∧ b.prefixNumerator d n=b.q^d*n := by
  have a := b.digitSum_prefix_then_tail d n
  have b' := b.prefix_numerator_identity d n
  rw [h,b.digitSum_zero,Nat.add_zero] at a
  rw [h,Nat.mul_zero,Nat.zero_add] at b'
  exact ⟨a.symm,b'.symm⟩

/-- The actual finite affine map associated to the true low-digit path from n.
The rational formula has a fixed nonzero denominator p^d; its numerator is
also suitable for reduction in finite residue groups in which p is invertible. -/
def affineNumerator (b : Base) (d n : Nat) (x : Int) : Int :=
  (b.q:Int)^d*x-(b.prefixNumerator d n:Int)

theorem actual_integer_paths_coalesce (b : Base) (d v k : Nat)
    (hl : b.parent d v=0) (hr : b.parent d (v+k)=0) (x : Int) :
    b.affineNumerator d v x=b.affineNumerator d (v+k) (x+(k:Int)) := by
  rw [affineNumerator, affineNumerator,
      (b.terminating_cut_recovers_integer_sum d v hl).2,
      (b.terminating_cut_recovers_integer_sum d (v+k) hr).2]
  push_cast
  ring

theorem terminating_cut_real_frequency_payload (b : Base) (d n : Nat) (h : b.parent d n=0) :
    (b.prefixNumerator d n:ℚ)/(b.q:ℚ)^d = (n:ℚ) := by
  have hq : 0<(b.q:ℚ) := Nat.cast_pos.mpr b.q_pos
  have hp : 0<(b.q:ℚ)^d := pow_pos hq _
  rw [(b.terminating_cut_recovers_integer_sum d n h).2]
  push_cast
  apply (div_eq_iff (ne_of_gt hp)).2
  exact mul_comm _ _

#print axioms digitSum_prefix_then_tail
#print axioms actual_integer_paths_coalesce
#print axioms terminating_cut_real_frequency_payload

end RationalBase.Base


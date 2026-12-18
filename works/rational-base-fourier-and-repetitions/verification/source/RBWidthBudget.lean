import RBInverseWidths
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.GeomSum

namespace RationalBase.Base

private theorem pos_p_int (b : Base) : 0 < (b.p:Int) := by have := b.p_pos; omega
private theorem pos_q_int (b : Base) : 0 < (b.q:Int) := by have := b.q_pos; omega

theorem leftCut_strict (b : Base) : StrictMono b.leftCut := by
  intro u v huv
  have hb := (b.difference_one_step_rounding u v).1
  have hgap : (b.p:Int) ≤ (b.p:Int)*(v-u) := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (show (1:Int)≤v-u by omega)
        (le_of_lt (pos_p_int b)))
  by_contra hn
  have hc : b.leftCut v-b.leftCut u≤0 := by omega
  have hq := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (pos_q_int b)) hc
  have hlt := b.qltp
  omega

theorem leftIter_strict (b : Base) (a : Nat) : StrictMono (b.leftIter a) := by
  induction a with
  | zero => exact strictMono_id
  | succ a ih =>
    intro u v h
    exact b.leftCut_strict (ih h)

theorem inverseWidth_pos (b : Base) (a : Nat) (x : Int) : 0<b.inverseWidth a x := by
  unfold inverseWidth
  have h := b.leftIter_strict a (show x<x+1 by omega)
  omega

def normalizedGap (b : Base) (d : Nat) (u v : Int) : Int :=
  (b.q:Int)^d*(b.leftIter d v-b.leftIter d u)-(b.p:Int)^d*(v-u)

def roundingBudget (b : Base) (d : Nat) : Int :=
  ((b.q:Int)-1)*((b.p:Int)^d-(b.q:Int)^d)

private theorem gap_recurrence (b : Base) (d : Nat) (u v : Int) :
    b.normalizedGap (d+1) u v =
      (b.p:Int)*b.normalizedGap d u v +
       (b.q:Int)^d*((b.q:Int)*(b.leftCut (b.leftIter d v)-b.leftCut (b.leftIter d u)) -
          (b.p:Int)*(b.leftIter d v-b.leftIter d u)) := by
  simp only [normalizedGap, leftIter, pow_succ]
  ring

private theorem budget_recurrence (b : Base) (d : Nat) :
    b.roundingBudget (d+1) = (b.p:Int)*b.roundingBudget d+
      ((b.p:Int)-(b.q:Int))*(b.q:Int)^d*((b.q:Int)-1) := by
  simp only [roundingBudget, pow_succ]
  ring

/-- Uniform simultaneous control for any pair of signed endpoints, including
the longer intervals needed for the translated overlap estimate. -/
theorem inverse_endpoints_rounding_bound (b : Base) (d : Nat) (u v : Int) :
    -b.roundingBudget d ≤ ((b.p:Int)-(b.q:Int))*b.normalizedGap d u v ∧
      ((b.p:Int)-(b.q:Int))*b.normalizedGap d u v≤b.roundingBudget d := by
  induction d with
  | zero => simp [roundingBudget, normalizedGap, leftIter]
  | succ d ih =>
    have ppos := pos_p_int b
    have qpos := pos_q_int b
    have hlt := b.qltp
    have mpq : 0≤((b.p:Int)-(b.q:Int))*(b.q:Int)^d :=
      mul_nonneg (by omega) (pow_nonneg (le_of_lt qpos) _)
    have step := b.difference_one_step_rounding (b.leftIter d u) (b.leftIter d v)
    have l0 := mul_le_mul_of_nonneg_left ih.1 (le_of_lt ppos)
    have u0 := mul_le_mul_of_nonneg_left ih.2 (le_of_lt ppos)
    have l1 := mul_le_mul_of_nonneg_left step.1 mpq
    have u1 := mul_le_mul_of_nonneg_left step.2 mpq
    have e : ((b.p:Int)-(b.q:Int))*b.normalizedGap (d+1) u v =
        (b.p:Int)*(((b.p:Int)-(b.q:Int))*b.normalizedGap d u v) +
         (((b.p:Int)-(b.q:Int))*(b.q:Int)^d) *
          ((b.q:Int)*(b.leftCut (b.leftIter d v)-b.leftCut (b.leftIter d u)) -
              (b.p:Int)*(b.leftIter d v-b.leftIter d u)) := by
      rw [gap_recurrence]
      ring
    rw [e,budget_recurrence]
    constructor
    · simp only [mul_neg] at l0 l1
      linarith only [l0,l1]
    · exact add_le_add u0 u1

#print axioms inverseWidth_pos
#print axioms inverse_endpoints_rounding_bound

end RationalBase.Base


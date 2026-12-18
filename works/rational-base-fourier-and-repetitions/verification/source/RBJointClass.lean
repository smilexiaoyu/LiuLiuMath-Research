import RBStoppingDifferences
import RBArithmeticProgression

open scoped BigOperators

namespace RationalBase.Base

theorem lowDigitList_stride (b : Base) (d n j : Nat) :
    b.lowDigitList d (n+b.p^d*j)=b.lowDigitList d n := by
  induction d generalizing n j with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm (b.p^d) b.p]
    simp only [lowDigitList,b.digit_stride,b.quotient_stride]
    rw [Nat.mul_left_comm b.q (b.p^d),ih]

def initialJointState {k H m : Nat} (h : Fin k→Fin (H+1)) : JointState k H m :=
  (h,fun _ => 0)

theorem joint_tail_common_for_class (b : Base) (k H m d n j : Nat)
    (u : JointState k H m)
    (h : jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d n) u)) (i : Fin k) :
    (b.digitSum (n+b.p^d*j+(u.1 i).val):ZMod m)+u.2 i =
      (b.jointRun k H m (b.lowDigitList d n) u).2 i+
        (b.digitSum (b.parent d n+b.q^d*j):ZMod m) := by
  have hh (i : Fin k) :
      ((b.jointRun k H m (b.lowDigitList d (n+b.p^d*j)) u).1 i).val=0 := by
    rw [b.lowDigitList_stride,←b.stoppingRun_carry_eq]
    exact h i
  have he := b.joint_actual_tail_shared k H m d (n+b.p^d*j) u hh i
  rwa [b.lowDigitList_stride,b.parent_stride] at he

theorem parent_exact_class_interval (b : Base) (d n X L : Nat) (hn : n<b.p^d) :
    ∃ J Y : Nat,
      J=apLength (b.p^d) n X L ∧
      ∀ (F : Nat→ℂ),
        (∑ j ∈ (Finset.range L).filter (fun j => (X+j)%(b.p^d)=n),F (b.parent d (X+j))) =
        ∑ j ∈ Finset.range J,F (Y+b.q^d*j) := by
  let P := b.p^d
  let Q := b.q^d
  have hp : 0<P := Nat.pow_pos b.p_pos
  let r := apOffset P n X
  let J := apLength P n X L
  let Y := b.parent d (X+r)
  refine ⟨J,Y,rfl,fun F=>?_⟩
  have he := ap_summation (fun v=>F (b.parent d v)) P n X L hp
  change (∑ j ∈ (Finset.range L).filter (fun j => (X+j)%P=n%P),F (b.parent d (X+j))) =
    ∑ j ∈ Finset.range J,F (b.parent d (X+r+P*j)) at he
  have hnP : n<P := hn
  rw [Nat.mod_eq_of_lt hnP] at he
  change _ = ∑ j ∈ Finset.range J,F (Y+Q*j)
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  rw [b.parent_stride]

#print axioms joint_tail_common_for_class
#print axioms parent_exact_class_interval
end RationalBase.Base

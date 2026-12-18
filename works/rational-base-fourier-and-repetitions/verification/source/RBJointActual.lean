import RBJointFinite
import RBActualPaths

namespace RationalBase.Base

def lowDigitList (b : Base) : Nat → Nat → List (Fin b.p)
  | 0,_ => []
  | d+1,n => ⟨b.digit n,b.digit_lt n⟩::lowDigitList b d (b.quotient n)

theorem lowDigitList_values (b : Base) (d n : Nat) :
    (b.lowDigitList d n).map Fin.val=b.prefixDigits d n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp only [lowDigitList,List.map_cons,prefixDigits,ih]

theorem jointRun_actual_prefix (b : Base) (k H m d n : Nat)
    (u : JointState k H m) (i : Fin k) :
    b.parent d (n+(u.1 i).val)=b.parent d n+((b.jointRun k H m (b.lowDigitList d n) u).1 i).val ∧
      (b.jointRun k H m (b.lowDigitList d n) u).2 i=
        u.2 i+((b.prefixDigits d (n+(u.1 i).val)).sum:ZMod m) := by
  induction d generalizing n u with
  | zero => simp [lowDigitList,jointRun,parent,prefixDigits]
  | succ d ih =>
    let g : Fin b.p := ⟨b.digit n,b.digit_lt n⟩
    let v := b.jointStep k H m g u
    have h := ih (b.quotient n) v
    have hx := b.carry_exact n (u.1 i).val
    change b.quotient (n+(u.1 i).val)=b.quotient n+(v.1 i).val ∧
      b.digit (n+(u.1 i).val)=b.shiftedDigit g.val (u.1 i).val at hx
    change b.parent d (b.quotient (n+(u.1 i).val)) =
      b.parent d (b.quotient n)+((b.jointRun k H m (b.lowDigitList d (b.quotient n)) v).1 i).val ∧
      (b.jointRun k H m (b.lowDigitList d (b.quotient n)) v).2 i =
        u.2 i+((b.prefixDigits (d+1) (n+(u.1 i).val)).sum:ZMod m)
    refine ⟨by rw [hx.1]; exact h.1,?_⟩
    rw [h.2,prefixDigits,List.sum_cons,Nat.cast_add,←add_assoc,hx.1,hx.2]
    rfl

theorem joint_actual_tail_shared (b : Base) (k H m d n : Nat)
    (u : JointState k H m)
    (hc : ∀ i, ((b.jointRun k H m (b.lowDigitList d n) u).1 i).val=0) :
    ∀ i, (b.digitSum (n+(u.1 i).val):ZMod m)+u.2 i =
      (b.jointRun k H m (b.lowDigitList d n) u).2 i+(b.digitSum (b.parent d n):ZMod m) := by
  intro i
  have h := b.jointRun_actual_prefix k H m d n u i
  have hd := b.digitSum_prefix_then_tail d (n+(u.1 i).val)
  have ht : b.parent d (n+(u.1 i).val)=b.parent d n := by simpa only [hc i,Nat.add_zero] using h.1
  rw [hd,Nat.cast_add,ht,h.2]
  ac_rfl

#print axioms jointRun_actual_prefix
#print axioms joint_actual_tail_shared
end RationalBase.Base

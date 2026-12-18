import RBStopping

namespace RationalBase.Base

theorem joint_absorbed_residues_diff (b : Base) (k H m : Nat) (l : List (Fin b.p))
    (u : JointState k H m) (h : jointAbsorbed u) (i j : Fin k) :
    (b.jointRun k H m l u).2 i-(b.jointRun k H m l u).2 j=u.2 i-u.2 j := by
  induction l generalizing u with
  | nil => rfl
  | cons d ds ih =>
    let v := b.jointStep k H m d u
    have hv : jointAbsorbed v := by
      intro i
      exact Nat.eq_zero_of_le_zero ((b.carry_nonincreasing d.isLt).trans (le_of_eq (h i)))
    change (b.jointRun k H m ds v).2 i-(b.jointRun k H m ds v).2 j=u.2 i-u.2 j
    rw [ih v hv]
    change u.2 i+(b.shiftedDigit d.val (u.1 i).val:ZMod m)-
      (u.2 j+(b.shiftedDigit d.val (u.1 j).val:ZMod m))=u.2 i-u.2 j
    rw [h i,h j,add_sub_add_right_eq_sub]

/-- The stopped state's residue differences coincide with those of the
unstopped chain. Thus adding a common independent uniform residue to
either vector gives exactly the same finite law. -/
theorem stoppingRun_residues_diff (b : Base) (k H m : Nat) (l : List (Fin b.p))
    (u : JointState k H m) (i j : Fin k) :
    (b.stoppingRun k H m l u).2 i-(b.stoppingRun k H m l u).2 j=
      (b.jointRun k H m l u).2 i-(b.jointRun k H m l u).2 j := by
  induction l generalizing u with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : jointAbsorbed u
    · rw [b.stoppingRun_freeze k H m _ u h,b.joint_absorbed_residues_diff k H m _ u h]
    · simp only [stoppingRun,stoppingStep,h,ite_false,jointRun,ih]

theorem stopping_actual_differences (b : Base) (k H m d n : Nat) (u : JointState k H m)
    (h : jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d n) u)) (i j : Fin k) :
    (b.stoppingRun k H m (b.lowDigitList d n) u).2 i-
      (b.stoppingRun k H m (b.lowDigitList d n) u).2 j =
      ((b.digitSum (n+(u.1 i).val):ZMod m)+u.2 i)-
      ((b.digitSum (n+(u.1 j).val):ZMod m)+u.2 j) := by
  rw [b.stoppingRun_residues_diff]
  have hc (s : Fin k) : ((b.jointRun k H m (b.lowDigitList d n) u).1 s).val=0 := by
    rw [←b.stoppingRun_carry_eq]
    exact h s
  rw [b.joint_actual_tail_shared k H m d n u hc i,b.joint_actual_tail_shared k H m d n u hc j,
    add_sub_add_right_eq_sub]

#print axioms stoppingRun_residues_diff
#print axioms stopping_actual_differences
end RationalBase.Base

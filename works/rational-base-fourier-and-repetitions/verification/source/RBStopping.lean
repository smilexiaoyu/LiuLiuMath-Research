import RBJointActual
import RBTerminalBank

namespace RationalBase.Base

/-- Store a finite carry state and freeze it at the first time all carries
are zero. The residues are then the actual pre-absorption sums. -/
def jointAbsorbed {k H m : Nat} (u : JointState k H m) : Prop :=
  ∀ i,(u.1 i).val=0

instance jointAbsorbed_decidable {k H m : Nat} (u : JointState k H m) :
    Decidable (jointAbsorbed u) := inferInstanceAs (Decidable (∀ i : Fin k,(u.1 i).val=0))

def stoppingStep (b : Base) (k H m : Nat) (d : Fin b.p) (u : JointState k H m) :
    JointState k H m :=
  if jointAbsorbed u then u else b.jointStep k H m d u

def stoppingRun (b : Base) (k H m : Nat) :
    List (Fin b.p) → JointState k H m → JointState k H m
  | [], u => u
  | d::ds,u => stoppingRun b k H m ds (b.stoppingStep k H m d u)

theorem stoppingRun_freeze (b : Base) (k H m : Nat) (l : List (Fin b.p))
    (u : JointState k H m) (h : jointAbsorbed u) :
    b.stoppingRun k H m l u=u := by
  induction l with
  | nil => rfl
  | cons d ds ih => simp only [stoppingRun,stoppingStep,h,ite_true,ih]

/-- Freezing the residue vector does not change any of the actual carry
coordinates. It only ensures the absorbing chain is finite and exact. -/
theorem stoppingRun_carry_eq (b : Base) (k H m : Nat) (l : List (Fin b.p))
    (u : JointState k H m) (i : Fin k) :
    ((b.stoppingRun k H m l u).1 i).val=((b.jointRun k H m l u).1 i).val := by
  induction l generalizing u with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : jointAbsorbed u
    · rw [b.stoppingRun_freeze k H m _ u h]
      rw [b.joint_absorbed_stays k H m _ u h i,h i]
    · simp only [stoppingRun,stoppingStep,h,ite_false,jointRun,ih]

theorem stopping_zero_absorbs (b : Base) (k H m : Nat) (u : JointState k H m) :
    jointAbsorbed (b.stoppingRun k H m (List.replicate H b.zeroDigit) u) := by
  intro i
  rw [b.stoppingRun_carry_eq]
  exact b.joint_zero_block_absorbs k H m u i

theorem stoppingRun_append (b : Base) (k H m : Nat) (u : JointState k H m) (L R : List (Fin b.p)) :
    b.stoppingRun k H m (L++R) u=b.stoppingRun k H m R (b.stoppingRun k H m L u) := by
  induction L generalizing u with
  | nil => rfl
  | cons d ds ih => exact ih (b.stoppingStep k H m d u)

theorem stopping_prefix_witness (b : Base) (k H m d n : Nat) (u : JointState k H m)
    (h : ∀ i, n+(u.1 i).val≤d) :
    jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d n) u) := by
  intro i
  rw [b.stoppingRun_carry_eq]
  have hh := (b.jointRun_actual_prefix k H m d n u i).1
  have hzero := b.parent_zero_of_ge (h i)
  rw [hzero] at hh
  omega

#print axioms stopping_zero_absorbs
#print axioms stopping_prefix_witness
end RationalBase.Base

import RBJointDigits
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

open scoped BigOperators

namespace RationalBase.Base

/-- Concrete finite states store both a bounded vector of true carry offsets and
the low digit-sum residues. The bound H is the largest offset in the pattern. -/
abbrev JointState (k H m : Nat) := (Fin k → Fin (H+1)) × (Fin k → ZMod m)

def jointStep (b : Base) (k H m : Nat) (d : Fin b.p) (state : JointState k H m) :
    JointState k H m :=
  (fun i => ⟨b.carry d.val (state.1 i).val,
    (b.carry_nonincreasing d.isLt).trans_lt (state.1 i).isLt⟩,
    fun i => state.2 i+(b.shiftedDigit d.val (state.1 i).val:ZMod m))

def jointRun (b : Base) (k H m : Nat) :
    List (Fin b.p) → JointState k H m → JointState k H m
  | [], u => u
  | d::ds,u => jointRun b k H m ds (b.jointStep k H m d u)

def zeroDigit (b : Base) : Fin b.p := ⟨0,b.p_pos⟩

theorem jointRun_append (b : Base) (k H m : Nat) (L R : List (Fin b.p)) (u : JointState k H m) :
    b.jointRun k H m (L++R) u = b.jointRun k H m R (b.jointRun k H m L u) := by
  induction L generalizing u with
  | nil => rfl
  | cons d ds ih => exact ih (b.jointStep k H m d u)

theorem jointRun_carry (b : Base) (k H m : Nat) (l : List (Fin b.p))
    (u : JointState k H m) (i : Fin k) :
    ((b.jointRun k H m l u).1 i).val = b.carryAlong (l.map Fin.val) (u.1 i).val := by
  induction l generalizing u with
  | nil => rfl
  | cons d ds ih =>
    change ((b.jointRun k H m ds (b.jointStep k H m d u)).1 i).val =
      b.carryAlong (ds.map Fin.val) (b.carry d.val (u.1 i).val)
    exact ih (b.jointStep k H m d u)

theorem joint_zero_block_absorbs (b : Base) (k H m : Nat) (u : JointState k H m) (i : Fin k) :
    ((b.jointRun k H m (List.replicate H b.zeroDigit) u).1 i).val=0 := by
  rw [b.jointRun_carry,List.map_replicate]
  exact b.carries_absorb_on_zeros H (u.1 i).val (Nat.le_of_lt_succ (u.1 i).isLt)

theorem joint_absorbed_stays (b : Base) (k H m : Nat) (l : List (Fin b.p))
    (u : JointState k H m) (h : ∀ i,(u.1 i).val=0) (i : Fin k) :
    ((b.jointRun k H m l u).1 i).val=0 := by
  rw [b.jointRun_carry,h]
  induction l with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons,carryAlong]
    have h0 : b.carry d.val 0=0 :=
      Nat.eq_zero_of_le_zero (b.carry_nonincreasing d.isLt)
    rwa [h0]

theorem joint_closed_block_absorption (b : Base) (k H m : Nat)
    (L R : List (Fin b.p)) (u : JointState k H m) (i : Fin k) :
    ((b.jointRun k H m (L++List.replicate H b.zeroDigit++R) u).1 i).val=0 := by
  rw [b.jointRun_append,b.jointRun_append]
  exact b.joint_absorbed_stays k H m _ _ (b.joint_zero_block_absorbs k H m _) _

#print axioms jointRun_carry
#print axioms joint_closed_block_absorption
end RationalBase.Base

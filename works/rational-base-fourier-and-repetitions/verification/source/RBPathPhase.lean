import RBBranchPath
import RBBezout
import Mathlib.Tactic.FieldSimp

namespace RationalBase.Base

section
variable {G : Type*} [CommGroup G]

def pathDigitSum (b : Base) : (d : Nat) → b.DigitPath d → Nat
  | 0, _ => 0
  | d+1, w => w.1.val+pathDigitSum b d w.2

noncomputable def pathValue (b : Base) (d : Nat) (w : b.DigitPath d) : ℚ :=
  (b.pathNumerator d w:ℚ)/(b.q:ℚ)^d

theorem pathValue_step (b : Base) (d : Nat) (w : b.DigitPath (d+1)) :
    b.pathValue (d+1) w=(w.1.val:ℚ)/(b.q:ℚ)+((b.p:ℚ)/(b.q:ℚ))*b.pathValue d w.2 := by
  have hq : (b.q:ℚ)≠0 := by exact_mod_cast (ne_of_gt b.q_pos)
  have hqd : (b.q:ℚ)^d≠0 := pow_ne_zero _ hq
  unfold pathValue
  change ((b.q^d*w.1.val+b.p*b.pathNumerator d w.2:Nat):ℚ)/(b.q:ℚ)^(d+1)=_
  push_cast
  rw [pow_succ]
  field_simp [hq,hqd]

theorem actualDigitPath_sum (b : Base) (d n : Nat) :
    b.pathDigitSum d (b.actualDigitPath d n)=(b.prefixDigits d n).sum := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp only [actualDigitPath,pathDigitSum,prefixDigits,List.sum_cons,ih]

noncomputable def digitFactor (b : Base) (ω : G) (χ : ℚ →+ Additive G)
    (a : Nat) (d : Fin b.p) : G :=
  ω^d.val * (χ ((((b.p:ℚ)/(b.q:ℚ))^a)*((d.val:ℚ)/(b.q:ℚ)))).toMul

noncomputable def pathFactor (b : Base) (ω : G) (χ : ℚ →+ Additive G) :
    (a d : Nat) → b.DigitPath d → G
  | _, 0, _ => 1
  | a, d+1, w => b.digitFactor ω χ a w.1 * pathFactor b ω χ (a+1) d w.2

theorem pathFactor_formula (b : Base) (ω : G) (χ : ℚ →+ Additive G) (a d : Nat)
    (w : b.DigitPath d) :
    b.pathFactor ω χ a d w=
      ω^(b.pathDigitSum d w)*(χ ((((b.p:ℚ)/(b.q:ℚ))^a)*b.pathValue d w)).toMul := by
  induction d generalizing a with
  | zero => simp [pathFactor,pathDigitSum,pathValue,pathNumerator]
  | succ d ih =>
    rw [pathFactor,ih,digitFactor,pathDigitSum,
       pow_add ω w.1.val (b.pathDigitSum d w.2),pathValue_step,mul_add,map_add,toMul_add]
    let r : ℚ := (b.p:ℚ)/(b.q:ℚ)
    have h : r^(a+1)*b.pathValue d w.2=r^a*(r*b.pathValue d w.2) := by
      rw [pow_succ,mul_assoc]
    rw [show ((b.p:ℚ)/(b.q:ℚ))^(a+1)*b.pathValue d w.2=
      ((b.p:ℚ)/(b.q:ℚ))^a*(((b.p:ℚ)/(b.q:ℚ))*b.pathValue d w.2) from h]
    ac_rfl

theorem actual_terminal_factor (b : Base) (ω : G) (χ : ℚ →+ Additive G) (a d n : Nat)
    (h : b.parent d n=0) :
    b.pathFactor ω χ a d (b.actualDigitPath d n)=
      ω^(b.digitSum n)*(χ ((((b.p:ℚ)/(b.q:ℚ))^a)*(n:ℚ))).toMul := by
  rw [b.pathFactor_formula,b.actualDigitPath_sum,
    (b.terminating_cut_recovers_integer_sum d n h).1,pathValue,b.actualDigitPath_numerator,
    b.terminating_cut_real_frequency_payload d n h]

theorem actual_terminal_ratio (b : Base) (ω : G) (χ : ℚ →+ Additive G)
    (a d v k : Nat) (hl : b.parent d v=0) (hr : b.parent d (v+k)=0) :
    b.pathFactor ω χ a d (b.actualDigitPath d (v+k)) /
      b.pathFactor ω χ a d (b.actualDigitPath d v) =
        ω^(actualIncrement b k v)*(χ ((((b.p:ℚ)/(b.q:ℚ))^a)*(k:ℚ))).toMul := by
  rw [b.actual_terminal_factor ω χ a d (v+k) hr,
    b.actual_terminal_factor ω χ a d v hl, actualIncrement, zpow_sub,zpow_natCast,zpow_natCast]
  push_cast
  rw [mul_add,map_add,toMul_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  let T := (χ ((((b.p:ℚ)/(b.q:ℚ))^a)*(v:ℚ))).toMul
  let K := (χ ((((b.p:ℚ)/(b.q:ℚ))^a)*(k:ℚ))).toMul
  change (ω^b.digitSum (v+k)*(T*K))*(T⁻¹*(ω^b.digitSum v)⁻¹) =
    (ω^b.digitSum (v+k)*(ω^b.digitSum v)⁻¹)*K
  calc
    _ = ((ω^b.digitSum (v+k)*(ω^b.digitSum v)⁻¹)*K)*(T*T⁻¹) := by ac_rfl
    _ = _ := by simp

#print axioms pathFactor_formula
#print axioms actual_terminal_ratio
end
end RationalBase.Base


import RBBlockAbsorption
import RBRationalResolvent
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators

namespace RationalBase.Base

noncomputable def killedStep (b : Base) (k H m : Nat) :
    Module.End ℚ (JointState k H m→ℚ) where
  toFun f u :=
    if jointAbsorbed u then 0 else
      (b.p:ℚ)⁻¹ * ∑ j : Fin b.p,
        if jointAbsorbed (b.stoppingStep k H m j u) then 0 else f (b.stoppingStep k H m j u)
  map_add' f g := by
    funext u
    simp only [Pi.add_apply]
    split_ifs with h
    · simp
    · rw [←mul_add,←Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp
  map_smul' r f := by
    funext u
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs with h
    · simp
    · rw [mul_left_comm r ((b.p:ℚ)⁻¹)]
      apply congrArg (fun t : ℚ => (b.p:ℚ)⁻¹*t)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp

theorem stoppingRun_path_zero (b : Base) (k H m : Nat) (u : JointState k H m)
    (d : Nat) (w : b.DigitPath d) (h : jointAbsorbed u) :
    jointAbsorbed (b.stoppingRun k H m (b.pathFinList d w) u) := by
  rw [b.stoppingRun_freeze k H m _ u h]
  exact h

theorem killed_transform_paths (b : Base) (k H m : Nat)
    (d : Nat) (f : JointState k H m→ℚ) (u : JointState k H m) :
    (((b.killedStep k H m)^(d+1)) f) u =
      ((b.p:ℚ)^(d+1))⁻¹*∑ w : b.DigitPath (d+1),
        if jointAbsorbed (b.stoppingRun k H m (b.pathFinList (d+1) w) u)
        then 0 else f (b.stoppingRun k H m (b.pathFinList (d+1) w) u) := by
  induction d generalizing u with
  | zero =>
    rw [Nat.zero_add,pow_one,pow_one]
    unfold killedStep
    change (if jointAbsorbed u then 0 else _)=(b.p:ℚ)⁻¹*∑ w : Fin b.p×b.DigitPath 0,_
    rw [Fintype.sum_prod_type]
    simp only [pathFinList,stoppingRun]
    have punit_sum (c : ℚ) : (∑ _ : b.DigitPath 0,c)=c := by
      change (∑ _ : PUnit,c)=c
      simp
    simp_rw [punit_sum]
    split_ifs with hu
    · simp [stoppingStep,hu]
    · rfl
  | succ d ih =>
    rw [pow_succ']
    change b.killedStep k H m (((b.killedStep k H m)^(d+1)) f) u=_
    unfold killedStep
    change (if jointAbsorbed u then 0 else _) =
      ((b.p:ℚ)^(d+1+1))⁻¹*∑ w : Fin b.p×b.DigitPath (d+1),_
    rw [Fintype.sum_prod_type]
    by_cases hu : jointAbsorbed u
    · simp only [hu,ite_true]
      simp_rw [b.stoppingRun_freeze k H m _ u hu,hu,ite_true,Finset.sum_const_zero,mul_zero]
    · simp only [hu,ite_false]
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      let v := b.stoppingStep k H m j u
      by_cases hv : jointAbsorbed v
      · change (b.p:ℚ)⁻¹*(if jointAbsorbed v then 0 else _) =
           _*∑ w : b.DigitPath (d+1),if jointAbsorbed (b.stoppingRun k H m (b.pathFinList (d+1) w) v)
             then 0 else _
        have he (w : b.DigitPath (d+1)) : jointAbsorbed (b.stoppingRun k H m (b.pathFinList (d+1) w) v) :=
          b.stoppingRun_path_zero k H m v (d+1) w hv
        simp only [hv,ite_true,he,Finset.sum_const_zero,mul_zero]
      · change (b.p:ℚ)⁻¹*(if jointAbsorbed v then 0 else (((b.killedStep k H m)^(d+1)) f) v) =
           ((b.p:ℚ)^(d+1+1))⁻¹*∑ w : b.DigitPath (d+1),
             if jointAbsorbed (b.stoppingRun k H m (b.pathFinList (d+1) w) v)
             then 0 else f (b.stoppingRun k H m (b.pathFinList (d+1) w) v)
        simp only [hv,ite_false]
        rw [ih v,pow_succ (b.p:ℚ) (d+1),mul_inv_rev,mul_assoc]

#print axioms killed_transform_paths
end RationalBase.Base

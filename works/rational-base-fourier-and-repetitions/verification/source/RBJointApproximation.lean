import RBJointHarmonic

open scoped BigOperators
namespace RationalBase.Base

theorem full_transform_paths (b : Base) (k H m : Nat)
    (d : Nat) (f : JointState k H m→ℚ) (u : JointState k H m) :
    (((b.fullStep k H m)^d) f) u =
      ((b.p:ℚ)^d)⁻¹*∑ w : b.DigitPath d,f (b.stoppingRun k H m (b.pathFinList d w) u) := by
  induction d generalizing u with
  | zero =>
    change f u=((b.p:ℚ)^0)⁻¹*∑ _ : PUnit,f u
    simp
  | succ d ih =>
    rw [pow_succ']
    change (b.p:ℚ)⁻¹*∑ j : Fin b.p,(((b.fullStep k H m)^d) f) (b.stoppingStep k H m j u) =
      ((b.p:ℚ)^(d+1))⁻¹*∑ w : Fin b.p×b.DigitPath d,f (b.stoppingRun k H m (b.pathFinList (d+1) w) u)
    rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change (b.p:ℚ)⁻¹*(((b.fullStep k H m)^d) f) (b.stoppingStep k H m j u) =
      ((b.p:ℚ)^(d+1))⁻¹*∑ w : b.DigitPath d,f
        (b.stoppingRun k H m (b.pathFinList d w) (b.stoppingStep k H m j u))
    rw [ih,pow_succ,mul_inv_rev,mul_assoc]

theorem fullStep_eq_killed_on_zero_boundary (b : Base) (k H m : Nat)
    (f : JointState k H m→ℚ) (hf : ∀ u,jointAbsorbed u→f u=0) :
    b.fullStep k H m f=b.killedStep k H m f := by
  classical
  funext u
  by_cases hu : jointAbsorbed u
  · rw [b.fullStep_absorbed k H m f u hu,hf u hu]
    simp only [killedStep,LinearMap.coe_mk,AddHom.coe_mk,hu,ite_true]
  · change _ = if jointAbsorbed u then 0 else _
    simp only [hu,ite_false]
    change (b.p:ℚ)⁻¹*∑ j : Fin b.p,f (b.stoppingStep k H m j u) =
      (b.p:ℚ)⁻¹*∑ j : Fin b.p,if jointAbsorbed (b.stoppingStep k H m j u) then 0
        else f (b.stoppingStep k H m j u)
    apply congrArg (fun a : ℚ => (b.p:ℚ)⁻¹*a)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h
    · exact hf _ h
    · rfl

theorem killed_pow_zero_boundary (b : Base) (k H m : Nat) (d : Nat)
    (f : JointState k H m→ℚ) (hf : ∀ u,jointAbsorbed u→f u=0)
    (u : JointState k H m) (hu : jointAbsorbed u) :
    (((b.killedStep k H m)^d) f) u=0 := by
  cases d with
  | zero => simpa only [Nat.mul_zero,pow_zero,one_mul,one_apply_eq_self] using hf u hu
  | succ d =>
    rw [pow_succ']
    simp only [mul_apply_eq_comp,killedStep,LinearMap.coe_mk,AddHom.coe_mk,hu,ite_true]

theorem full_pow_eq_killed_on_zero_boundary (b : Base) (k H m : Nat) (d : Nat)
    (f : JointState k H m→ℚ) (hf : ∀ u,jointAbsorbed u→f u=0) :
    ((b.fullStep k H m)^d) f=((b.killedStep k H m)^d) f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
    exact b.fullStep_eq_killed_on_zero_boundary k H m _
      (fun u hu=>b.killed_pow_zero_boundary k H m d f hf u hu)

theorem contract_block_iterations (b : Base) (k H m n : Nat)
    (f : JointState k H m→ℚ) (M : ℚ) (hf : ∀ u,|f u|≤M)
    (u : JointState k H m) :
    |(((b.killedStep k H m)^((H+1)*n)) f) u|≤(1-((b.p:ℚ)^(H+1))⁻¹)^n*M := by
  let P := b.killedStep k H m
  let D := H+1
  let α := 1-((b.p:ℚ)^D)⁻¹
  have hp : (1:ℚ)≤b.p := by exact_mod_cast b.p_pos
  have hα : 0≤α := sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hp))
  change |((P^(D*n)) f) u|≤α^n*M
  induction n generalizing u with
  | zero => simpa only [Nat.mul_zero,pow_zero,one_mul,one_apply_eq_self] using hf u
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (D*n),pow_add,mul_apply_eq_comp]
    have h := b.killed_transform_contracts k H m ((P^(D*n)) f) (α^n*M) ih u
    exact h.trans_eq (by change α*(α^n*M)=α^(n+1)*M; rw [pow_succ',mul_assoc])

theorem joint_harmonic_approximation (b : Base) (k H m n : Nat)
    (f payoff : JointState k H m→ℚ)
    (hE : b.fullStep k H m f=f) (ha : ∀ u,jointAbsorbed u→f u=payoff u)
    (M : ℚ) (hM : ∀ u,|f u-absorbingReward payoff u|≤M)
    (u : JointState k H m) :
    |f u-(((b.fullStep k H m)^((H+1)*n)) (absorbingReward payoff)) u|≤
      (1-((b.p:ℚ)^(H+1))⁻¹)^n*M := by
  let E := b.fullStep k H m
  let P := b.killedStep k H m
  let R := absorbingReward payoff
  have hs (d : Nat) : (E^d) f=f := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [pow_succ,mul_apply_eq_comp,show E f=f from hE,ih]
  have hz (v : JointState k H m) (hv : jointAbsorbed v) : (f-R) v=0 := by
    change f v-absorbingReward payoff v=0
    simp only [ha v hv,absorbingReward,hv,ite_true,sub_self]
  have he (d : Nat) : (E^d) (f-R)=(P^d) (f-R) :=
    b.full_pow_eq_killed_on_zero_boundary k H m d _ hz
  have he' : f u-((E^((H+1)*n)) R) u=((P^((H+1)*n)) (f-R)) u := by
    rw [←he,map_sub,hs]
    rfl
  change |f u-((E^((H+1)*n)) R) u|≤_
  rw [he']
  exact b.contract_block_iterations k H m n (f-R) M hM u

#print axioms joint_harmonic_approximation
end RationalBase.Base

import RBKilledResolvent

open scoped BigOperators
namespace RationalBase.Base

noncomputable def fullStep (b : Base) (k H m : Nat) :
    Module.End ℚ (JointState k H m→ℚ) where
  toFun f u :=
    (b.p:ℚ)⁻¹ * ∑ j : Fin b.p,f (b.stoppingStep k H m j u)
  map_add' f g := by
    funext u
    simp only [Pi.add_apply,Finset.sum_add_distrib,mul_add]
  map_smul' r f := by
    funext u
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,←Finset.mul_sum]
    rw [mul_left_comm]

noncomputable def absorbingReward {k H m : Nat} (payoff : JointState k H m→ℚ)
    (u : JointState k H m) : ℚ :=
  if jointAbsorbed u then payoff u else 0

theorem fullStep_absorbed (b : Base) (k H m : Nat) (f : JointState k H m→ℚ)
    (u : JointState k H m) (h : jointAbsorbed u) :
    b.fullStep k H m f u=f u := by
  classical
  change (b.p:ℚ)⁻¹*∑ j : Fin b.p,f (b.stoppingStep k H m j u)=f u
  simp only [stoppingStep,h,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←mul_assoc]
  have hp : (b.p:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt b.p_pos)
  rw [inv_mul_cancel₀ hp,one_mul]

/-- The unique rational harmonic extension of a prescribed reward on the
absorbing states of the concrete carry chain. -/
theorem joint_rational_harmonic_extension (b : Base) (k H m : Nat) [NeZero m]
    (payoff : JointState k H m→ℚ) :
    ∃ f : JointState k H m→ℚ, b.fullStep k H m f=f ∧ ∀ u,jointAbsorbed u→f u=payoff u := by
  classical
  let base := absorbingReward payoff
  let P := b.killedStep k H m
  let E := b.fullStep k H m
  obtain ⟨f,hf,-⟩ := rational_harmonic_unique P (b.joint_killed_resolvent k H m) (E base)
  have hu (u : JointState k H m) : f u-P f u=E base u := congrFun hf u
  have ha (u : JointState k H m) (h : jointAbsorbed u) : f u=payoff u := by
    have hh := hu u
    have hp : P f u=0 := by simp only [P,killedStep,LinearMap.coe_mk,AddHom.coe_mk,h,ite_true]
    rw [hp,sub_zero,b.fullStep_absorbed k H m base u h] at hh
    simpa only [base,absorbingReward,h,ite_true] using hh
  refine ⟨f,funext (fun u=>?_),ha⟩
  by_cases h : jointAbsorbed u
  · exact b.fullStep_absorbed k H m f u h
  · have e : P f u+E base u=E f u := by
      change (if jointAbsorbed u then 0 else (b.p:ℚ)⁻¹*∑ j : Fin b.p,
        if jointAbsorbed (b.stoppingStep k H m j u) then 0 else f (b.stoppingStep k H m j u))+
        ((b.p:ℚ)⁻¹*∑ j : Fin b.p,base (b.stoppingStep k H m j u))=
        (b.p:ℚ)⁻¹*∑ j : Fin b.p,f (b.stoppingStep k H m j u)
      simp only [h,ite_false]
      rw [←mul_add,←Finset.sum_add_distrib]
      apply congrArg (fun t : ℚ => (b.p:ℚ)⁻¹*t)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      let v := b.stoppingStep k H m j u
      change (if jointAbsorbed v then 0 else f v)+base v=f v
      by_cases hv : jointAbsorbed v
      · simp only [hv,ite_true,base,absorbingReward,zero_add,ha v hv]
      · simp only [hv,ite_false,base,absorbingReward,add_zero]
    -- Expand the branch guard for P at the chosen transient state.
    exact e.symm.trans (by linarith only [hu u])

#print axioms joint_rational_harmonic_extension
end RationalBase.Base

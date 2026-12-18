import RBJointClassBound

open scoped BigOperators

namespace RationalBase.Base

theorem joint_good_class_count_identification (b : Base) {k H m : Nat} [NeZero m]
    (u : JointState k H m) (target : Fin k→ZMod m) (d w X L : Nat) (i : Fin k)
    (hw : w<b.p^d)
    (hAbs : jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d w) u)) :
    let lowSums := (b.jointRun k H m (b.lowDigitList d w) u).2
    let J := apLength (b.p^d) w X L
    ∃ Y : Nat,b.jointClassCount u target d w X L =
      if commonResidueRequest target lowSums i
      then b.sampledTailCount m (target i-lowSums i).val (b.q^d) Y J else 0 := by
  classical
  let lowSums := (b.jointRun k H m (b.lowDigitList d w) u).2
  obtain ⟨J,Y,rfl,he⟩ := b.parent_exact_class_interval d w X L hw
  refine ⟨Y,?_⟩
  let j0 := (target i-lowSums i).val
  let A := (Finset.range L).filter (fun j => (X+j)%b.p^d=w)
  have F : b.jointClassCount u target d w X L =
      ∑ j ∈ A,if b.jointPatternAt u target (X+j) then (1:Nat) else 0 := by
    unfold jointClassCount A
    rw [←Finset.sum_filter,Finset.filter_filter]
    simp
  rw [F]
  change (∑ j ∈ A,if b.jointPatternAt u target (X+j) then (1:Nat) else 0) =
    (if commonResidueRequest target lowSums i then b.sampledTailCount m j0 (b.q^d) Y (apLength (b.p^d) w X L) else 0)
  by_cases h : commonResidueRequest target lowSums i
  · simp only [h,ite_true]
    have E : (∑ j ∈ A,if b.jointPatternAt u target (X+j) then (1:Nat) else 0) =
        ∑ j ∈ A,if b.digitSum (b.parent d (X+j))%m=j0 then (1:Nat) else 0 := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hf := b.joint_good_class_indicator u target d w (X+j) i (Finset.mem_filter.mp hj).2 hAbs
      change b.jointPatternAt u target (X+j) ↔ _ ∧ _ at hf
      have h' : commonResidueRequest target (b.jointRun k H m (b.lowDigitList d w) u).2 i := h
      simp only [hf,h',true_and,j0,lowSums]
    rw [E]
    have h1 := he (fun n => if b.digitSum n%m=j0 then (1:ℂ) else 0)
    have h2 :
        ((∑ j ∈ A,if b.digitSum (b.parent d (X+j))%m=j0 then (1:Nat) else 0:Nat):ℂ) =
          ((∑ j ∈ Finset.range (apLength (b.p^d) w X L),
            if b.digitSum (Y+b.q^d*j)%m=j0 then (1:Nat) else 0:Nat):ℂ) := by
      simpa only [A,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using h1
    apply Nat.cast_injective (R:=ℂ)
    rw [h2]
    congr 1
    unfold sampledTailCount
    have hj0 : j0<m := ZMod.val_lt _
    rw [Nat.mod_eq_of_lt hj0,←Finset.sum_filter]
    simp
  · simp only [h,ite_false]
    apply Finset.sum_eq_zero
    intro j hj
    have hf := b.joint_good_class_indicator u target d w (X+j) i (Finset.mem_filter.mp hj).2 hAbs
    change b.jointPatternAt u target (X+j) ↔ _ ∧ _ at hf
    have h' : ¬commonResidueRequest target (b.jointRun k H m (b.lowDigitList d w) u).2 i := h
    simp only [hf,h',false_and,ite_false]

theorem joint_good_class_count_estimate (b : Base) (hc : Nat.Coprime b.p b.q) (m : Nat) (hm : 0<m) :
    ∃ η C : ℝ,0<η ∧ η≤1/2 ∧ 0≤C ∧
      ∀ (k H : Nat) (u : JointState k H m) (target : Fin k→ZMod m) (d w X L : Nat) (i : Fin k),
        w<b.p^d → jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d w) u) →
    let J := apLength (b.p^d) w X L
    let lowSums := (b.jointRun k H m (b.lowDigitList d w) u).2
    |(b.jointClassCount u target d w X L:ℝ)-classReferenceProbability target lowSums i*(J:ℝ)| ≤
      C*(((b.q^d)*J:Nat):ℝ)^(1-η) := by
  classical
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  obtain ⟨η,C,hη,hη',hC,h⟩ := b.tail_progression_joint_bound hc m hm
  refine ⟨η,C,hη,hη',hC,fun k H u target d w X L i hw hAbs=>?_⟩
  obtain ⟨Y,hY⟩ := b.joint_good_class_count_identification u target d w X L i hw hAbs
  let lowSums := (b.jointRun k H m (b.lowDigitList d w) u).2
  let J := apLength (b.p^d) w X L
  change |(b.jointClassCount u target d w X L:ℝ)-classReferenceProbability target lowSums i*(J:ℝ)| ≤ _
  unfold classReferenceProbability
  change b.jointClassCount u target d w X L=(if commonResidueRequest target lowSums i
    then b.sampledTailCount m (target i-lowSums i).val (b.q^d) Y J else 0) at hY
  rw [hY]
  by_cases hs : commonResidueRequest target lowSums i
  · simp only [hs,ite_true]
    rw [mul_comm ((m:ℝ)⁻¹) (J:ℝ),←div_eq_mul_inv]
    exact h d Y (target i-lowSums i).val J
  · simp only [hs,ite_false,Nat.cast_zero,zero_mul,sub_zero,abs_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)

#print axioms joint_good_class_count_estimate
end RationalBase.Base

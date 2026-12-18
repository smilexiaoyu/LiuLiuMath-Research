import RBJointPayoff

open scoped BigOperators
namespace RationalBase.Base

noncomputable def jointCount (b : Base) {k H m : Nat} (u : JointState k H m)
    (target : Fin k→ZMod m) (X L : Nat) : Nat := by
  classical
  exact ((Finset.range L).filter (fun j => b.jointPatternAt u target (X+j))).card

theorem sum_true_residue_classes (b : Base) {k H m : Nat}
    (u : JointState k H m) (target : Fin k→ZMod m) (d X L : Nat) :
    ∑ w : Fin (b.p^d),b.jointClassCount u target d w.val X L=b.jointCount u target X L := by
  classical
  have cls (w : Fin (b.p^d)) :
      b.jointClassCount u target d w.val X L =
        ∑ j ∈ Finset.range L,if (X+j)%b.p^d=w.val ∧ b.jointPatternAt u target (X+j)
          then (1:Nat) else 0 := by
    unfold jointClassCount
    rw [←Finset.sum_filter]
    simp
  have cnt :
      b.jointCount u target X L =
        ∑ j ∈ Finset.range L,if b.jointPatternAt u target (X+j) then (1:Nat) else 0 := by
    unfold jointCount
    rw [←Finset.sum_filter]
    simp
  simp_rw [cls]
  rw [cnt,Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : b.jointPatternAt u target (X+j)
  · let r : Fin (b.p^d) := ⟨(X+j)%b.p^d,Nat.mod_lt _ (Nat.pow_pos b.p_pos)⟩
    have eq (w : Fin (b.p^d)) : ((X+j)%b.p^d=w.val) ↔ r=w :=
      ⟨fun h => Fin.ext (show r.val=w.val from h),fun he=>congrArg Fin.val he⟩
    simp only [hj,and_true,eq,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  · simp only [hj,and_false,ite_false,Finset.sum_const_zero]

noncomputable def jointClassMass (b : Base) {k H m : Nat}
    (u : JointState k H m) (target : Fin k→ZMod m) (d w : Nat) (i : Fin k) : ℝ := by
  classical
  exact if jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d w) u)
    then classReferenceProbability target (b.jointRun k H m (b.lowDigitList d w) u).2 i else 0

theorem jointCutMass_classMass (b : Base) (hc : Nat.Coprime b.p b.q)
    {k H m : Nat} (target : Fin k→ZMod m) (i : Fin k) (u : JointState k H m) (d : Nat) :
    (b.jointCutMass target i u d:ℝ) =
       ((b.p:ℝ)^d)⁻¹*∑ w : Fin (b.p^d),b.jointClassMass u target d w.val i := by
  classical
  rw [b.jointCutMass_classes hc target i u d]
  push_cast
  congr 1
  refine Finset.sum_congr rfl (fun w _ => ?_)
  let z := b.stoppingRun k H m (b.lowDigitList d w.val) u
  let v := b.jointRun k H m (b.lowDigitList d w.val) u
  change ((absorbingReward (uniformResiduePayoff target i) z:ℚ):ℝ) =
    if jointAbsorbed z then classReferenceProbability target v.2 i else 0
  unfold absorbingReward
  push_cast
  split_ifs with hz
  · rw [classReferenceProbability_diff_invariant target v.2 z.2 i
      (fun j => (b.stoppingRun_residues_diff k H m _ u j i).symm)]
    unfold uniformResiduePayoff classReferenceProbability
    split_ifs <;> push_cast <;> rfl
  · rfl

theorem jointClassCount_le_apLength (b : Base) {k H m : Nat}
    (u : JointState k H m) (target : Fin k→ZMod m) (d w X L : Nat) (hw : w<b.p^d) :
    b.jointClassCount u target d w X L≤apLength (b.p^d) w X L := by
  classical
  let A := (Finset.range L).filter (fun j => (X+j)%b.p^d=w)
  have h : b.jointClassCount u target d w X L≤A.card := by
    unfold jointClassCount A
    exact Finset.card_le_card (by
      intro j hj
      obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj,he.1⟩)
  have he := ap_summation (fun _ => (1:ℤ)) (b.p^d) w X L (Nat.pow_pos b.p_pos)
  rw [Nat.mod_eq_of_lt hw] at he
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at he
  have he' : (A.card:ℤ)=(apLength (b.p^d) w X L:ℤ) := he
  exact h.trans_eq (by exact_mod_cast he')

#print axioms sum_true_residue_classes
#print axioms jointCutMass_classMass
end RationalBase.Base

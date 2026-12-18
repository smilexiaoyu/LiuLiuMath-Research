import RBJointClassBound
import RBJointApproximation
import RBAlignedBlock

open scoped BigOperators

namespace RationalBase.Base

noncomputable def uniformResiduePayoff {k H m : Nat} (target : Fin k→ZMod m)
    (i : Fin k) (u : JointState k H m) : ℚ :=
  if commonResidueRequest target u.2 i then (m:ℚ)⁻¹ else 0

theorem uniformResiduePayoff_is_uniform {k H m : Nat} [NeZero m] (target : Fin k→ZMod m)
    (i : Fin k) (u : JointState k H m) :
    uniformResiduePayoff target i u =
      (m:ℚ)⁻¹ * ∑ r : ZMod m, (if ∀ j : Fin k,r+u.2 j=target j then (1:ℚ) else 0) := by
  classical
  let r₀ := target i-u.2 i
  have E (r : ZMod m) :
      (∀ j : Fin k,r+u.2 j=target j) ↔ commonResidueRequest target u.2 i ∧ r=r₀ := by
    constructor
    · intro h
      have h' (j : Fin k) : r=target j-u.2 j := (eq_sub_iff_add_eq).mpr (h j)
      exact ⟨fun j => (h' j).symm.trans (h' i),h' i⟩
    · rintro ⟨h,rfl⟩ j
      rw [show r₀=target j-u.2 j from (h j).symm,sub_add_cancel]
  simp_rw [E]
  by_cases h : commonResidueRequest target u.2 i
  · simp only [uniformResiduePayoff,h,true_and,ite_true,
      Finset.sum_ite_eq',Finset.mem_univ,mul_one]
  · simp only [uniformResiduePayoff,h,false_and,ite_false,Finset.sum_const_zero,mul_zero]

theorem uniformResiduePayoff_bounds {k H m : Nat} (hm : 0<m) (target : Fin k→ZMod m)
    (i : Fin k) (u : JointState k H m) : 0≤uniformResiduePayoff target i u ∧
      uniformResiduePayoff target i u≤1 := by
  classical
  unfold uniformResiduePayoff
  split_ifs
  · exact ⟨inv_nonneg.mpr (Nat.cast_nonneg _),
      inv_le_one_of_one_le₀ (by exact_mod_cast hm)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem uniformResiduePayoff_change_rep {k H m : Nat} (target : Fin k→ZMod m)
    (i : Fin k) (s t : JointState k H m) (h : ∀ j,s.2 j-s.2 i=t.2 j-t.2 i) :
    uniformResiduePayoff target i s=uniformResiduePayoff target i t := by
  have hh := classReferenceProbability_diff_invariant target s.2 t.2 i h
  have cast (u : JointState k H m) :
      (uniformResiduePayoff target i u:ℝ)=classReferenceProbability target u.2 i := by
    unfold uniformResiduePayoff classReferenceProbability
    split_ifs <;> simp
  exact_mod_cast ((cast s).trans (hh.trans (cast t).symm))

/-- Finite, rational absorption mass for the prescribed target, with
a common uniform residue added on the absorbing part. -/
noncomputable def jointCutMass (b : Base) {k H m : Nat} (target : Fin k→ZMod m)
    (i : Fin k) (u : JointState k H m) (d : Nat) : ℚ :=
  (((b.fullStep k H m)^d) (absorbingReward (uniformResiduePayoff target i))) u

theorem pathFinList_actual (b : Base) (d n : Nat) :
    b.pathFinList d (b.actualDigitPath d n)=b.lowDigitList d n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp only [pathFinList,actualDigitPath,lowDigitList,ih]

theorem jointCutMass_classes (b : Base) (hc : Nat.Coprime b.p b.q)
    {k H m : Nat} (target : Fin k→ZMod m) (i : Fin k) (u : JointState k H m) (d : Nat) :
    b.jointCutMass target i u d =
      ((b.p:ℚ)^d)⁻¹*∑ w : Fin (b.p^d),absorbingReward (uniformResiduePayoff target i)
           (b.stoppingRun k H m (b.lowDigitList d w.val) u) := by
  rw [jointCutMass,b.full_transform_paths]
  congr 1
  rw [←(b.actualLowPathEquiv hc d).sum_comp (fun w : b.DigitPath d =>
       absorbingReward (uniformResiduePayoff target i) (b.stoppingRun k H m (b.pathFinList d w) u))]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  change absorbingReward _ (b.stoppingRun k H m (b.pathFinList d (b.actualDigitPath d w.val)) u)=_
  rw [b.pathFinList_actual]

#print axioms uniformResiduePayoff_is_uniform
#print axioms jointCutMass_classes
end RationalBase.Base

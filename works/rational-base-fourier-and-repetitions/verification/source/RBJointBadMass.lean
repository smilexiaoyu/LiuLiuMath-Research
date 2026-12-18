import RBJointClassSum
import RBJointClassEstimate

open scoped BigOperators

namespace RationalBase.Base

theorem actual_bad_class_weight (b : Base) (hc : Nat.Coprime b.p b.q)
    {k H m : Nat} (u : JointState k H m) (n : Nat) :
    let d := (H+1)*n
    ((b.p:ℝ)^d)⁻¹*∑ w : Fin (b.p^d),
      (if jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d w.val) u) then (0:ℝ) else 1) ≤
      (1-((b.p:ℝ)^(H+1))⁻¹)^n := by
  classical
  let d := (H+1)*n
  let R : JointState k H m→ℚ := absorbingReward (fun _=>(1:ℚ))
  let f : JointState k H m→ℚ := fun _=>1
  let E := b.fullStep k H m
  have hE : E f=f := by
    funext z
    change (b.p:ℚ)⁻¹*∑ _ : Fin b.p,(1:ℚ)=1
    have h : (b.p:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt b.p_pos)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,inv_mul_cancel₀ h]
  have hb (z : JointState k H m) : |f z-R z|≤1 := by
    simp only [f,R,absorbingReward]
    split_ifs <;> norm_num
  have h := b.joint_harmonic_approximation k H m n f (fun _=>1) hE (by intros; rfl) 1 hb u
  change |1-((E^d) R) u| ≤ _ at h
  rw [mul_one] at h
  have he : ((E^d) R) u = ((b.p:ℚ)^d)⁻¹*∑ w : Fin (b.p^d),
      if jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d w.val) u) then (1:ℚ) else 0 := by
    rw [b.full_transform_paths]
    congr 1
    rw [←(b.actualLowPathEquiv hc d).sum_comp (fun w : b.DigitPath d => R (b.stoppingRun k H m (b.pathFinList d w) u))]
    refine Finset.sum_congr rfl (fun j _=> ?_)
    change R (b.stoppingRun k H m (b.pathFinList d (b.actualDigitPath d j.val)) u)=_
    rw [b.pathFinList_actual]
    rfl
  let B (w : Fin (b.p^d)) : ℚ := if jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d w.val) u) then 0 else 1
  have eB : (∑ w : Fin (b.p^d),B w) =
      (b.p:ℚ)^d-∑ w : Fin (b.p^d),
        (if jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d w.val) u) then (1:ℚ) else 0) := by
    rw [show (b.p:ℚ)^d=∑ _ : Fin (b.p^d),(1:ℚ) by simp [nsmul_eq_mul],←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun w _=> ?_)
    unfold B
    split_ifs <;> norm_num
  have hP : (b.p:ℚ)^d≠0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt b.p_pos))
  have eq : ((b.p:ℚ)^d)⁻¹*∑ w : Fin (b.p^d),B w=1-((E^d) R) u := by
    rw [eB,mul_sub,inv_mul_cancel₀ hP,he]
  have out := eq.trans_le ((le_abs_self _).trans h)
  unfold B at out
  change ((b.p:ℝ)^d)⁻¹*∑ w : Fin (b.p^d),
    (if jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d w.val) u) then (0:ℝ) else 1) ≤
    (1-((b.p:ℝ)^(H+1))⁻¹)^n
  have hr := (Rat.cast_le (K:=ℝ)).mpr out
  push_cast at hr
  refine (by simpa only [Rat.cast_ofNat, apply_ite, Rat.cast_zero, Rat.cast_one] using hr)

theorem real_tail_span_le_twice (b : Base) (d X L w : Nat) (h : b.p^d≤L) :
    (((b.q^d)*(apLength (b.p^d) w X L):Nat):ℝ)≤2*(L:ℝ) := by
  let P := b.p^d
  let Q := b.q^d
  let J := apLength P w X L
  have hQ : (Q:ℝ)≤P := by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_of_lt b.qltp) d)
  have hP : (0:ℝ)<P := Nat.cast_pos.mpr (Nat.pow_pos b.p_pos)
  have hL : (P:ℝ)≤L := by exact_mod_cast h
  have hJ : (J:ℝ)≤(L:ℝ)/(P:ℝ)+1 := by
    have he := (abs_le.mp (apLength_error P w X L (Nat.pow_pos b.p_pos))).2
    linarith only [he]
  have hh := mul_le_mul hQ hJ (Nat.cast_nonneg J) (le_of_lt hP)
  change ((Q*J:Nat):ℝ)≤_
  rw [Nat.cast_mul]
  refine hh.trans ?_
  rw [mul_add,mul_one,show (P:ℝ)*((L:ℝ)/(P:ℝ))=L by field_simp]
  linarith only [hL]

#print axioms actual_bad_class_weight
#print axioms real_tail_span_le_twice
end RationalBase.Base

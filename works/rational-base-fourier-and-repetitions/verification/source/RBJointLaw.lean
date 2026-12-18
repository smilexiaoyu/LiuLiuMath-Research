import RBJointPositive
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
namespace RationalBase.Base

noncomputable def jointHarmonic (b : Base) {k H m : Nat} [NeZero m]
    (target : Fin k→ZMod m) (i : Fin k) : JointState k H m→ℚ :=
  (b.joint_rational_harmonic_extension k H m (uniformResiduePayoff target i)).choose

theorem jointHarmonic_eq_step (b : Base) {k H m : Nat} [NeZero m]
    (target : Fin k→ZMod m) (i : Fin k) :
    b.fullStep k H m (b.jointHarmonic (H:=H) target i) = b.jointHarmonic target i :=
  (b.joint_rational_harmonic_extension k H m (uniformResiduePayoff target i)).choose_spec.1

theorem jointHarmonic_eq_boundary (b : Base) {k H m : Nat} [NeZero m]
    (target : Fin k→ZMod m) (i : Fin k) (u : JointState k H m) (hu : jointAbsorbed u) :
    b.jointHarmonic target i u=uniformResiduePayoff target i u :=
  (b.joint_rational_harmonic_extension k H m (uniformResiduePayoff target i)).choose_spec.2 u hu

theorem jointHarmonic_unique (b : Base) (k H m : Nat) [NeZero m]
    (f g : JointState k H m→ℚ) (hf : b.fullStep k H m f=f) (hg : b.fullStep k H m g=g)
    (hb : ∀ u,jointAbsorbed u→f u=g u) : f=g := by
  have h₁ : b.fullStep k H m (f-g)=f-g := by rw [map_sub,hf,hg]
  have h₂ : b.fullStep k H m (g-f)=g-f := by rw [map_sub,hf,hg]
  funext u
  apply le_antisymm
  · have h := b.harmonic_boundary_nonnegative k H m (g-f) h₂ (by
      intro v hv; simp only [Pi.sub_apply,hb v hv,sub_self,le_rfl]) u
    exact sub_nonneg.mp h
  · have h := b.harmonic_boundary_nonnegative k H m (f-g) h₁ (by
      intro v hv; simp only [Pi.sub_apply,hb v hv,sub_self,le_rfl]) u
    exact sub_nonneg.mp h

theorem fullStep_one (b : Base) (k H m : Nat) :
    b.fullStep k H m 1=1 := by
  funext z
  change (b.p:ℚ)⁻¹*∑ _ : Fin b.p,(1:ℚ)=1
  have h : (b.p:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt b.p_pos)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,inv_mul_cancel₀ h]

theorem jointHarmonic_bounds (b : Base) {k H m : Nat} [NeZero m]
    (target : Fin k→ZMod m) (i : Fin k) (u : JointState k H m) :
    0≤b.jointHarmonic target i u ∧ b.jointHarmonic target i u≤1 := by
  let f : JointState k H m→ℚ := b.jointHarmonic target i
  have hf : b.fullStep k H m f=f := b.jointHarmonic_eq_step target i
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hb (v : JointState k H m) (hv : jointAbsorbed v) : 0≤f v ∧ f v≤1 := by
    change 0≤b.jointHarmonic target i v ∧ b.jointHarmonic target i v≤1
    rw [b.jointHarmonic_eq_boundary target i v hv]
    exact uniformResiduePayoff_bounds hm target i v
  refine ⟨b.harmonic_boundary_nonnegative k H m f hf (fun v hv=>(hb v hv).1) u,?_⟩
  have hg : b.fullStep k H m (1-f)=1-f := by rw [map_sub,hf,b.fullStep_one]
  have hpos := b.harmonic_boundary_nonnegative k H m (1-f) hg
    (fun v hv=>by change 0≤1-f v; exact sub_nonneg.mpr (hb v hv).2) u
  exact sub_nonneg.mp hpos

theorem sum_uniformResiduePayoff {k H m : Nat} [NeZero m] (i : Fin k) (u : JointState k H m) :
    ∑ t : (Fin k→ZMod m),uniformResiduePayoff t i u=1 := by
  classical
  simp_rw [uniformResiduePayoff_is_uniform]
  rw [←Finset.mul_sum,Finset.sum_comm]
  have h (r : ZMod m) :
      ∑ t : (Fin k→ZMod m),(if ∀ j : Fin k,r+u.2 j=t j then (1:ℚ) else 0)=1 := by
    have ee (t : Fin k→ZMod m) : (∀ j : Fin k,r+u.2 j=t j) ↔ (fun j=>r+u.2 j)=t :=
      ⟨funext,fun h j=>congrFun h j⟩
    simp only [ee,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

theorem jointHarmonic_mass_one (b : Base) {k H m : Nat} [NeZero m]
    (i : Fin k) (u : JointState k H m) :
    ∑ t : (Fin k→ZMod m), b.jointHarmonic t i u=1 := by
  classical
  let F : JointState k H m→ℚ := ∑ t : (Fin k→ZMod m),b.jointHarmonic t i
  have hF : b.fullStep k H m F=F := by
    simp only [F,map_sum,b.jointHarmonic_eq_step]
  have hB (v : JointState k H m) (hv : jointAbsorbed v) : F v=1 := by
    simp only [F,Finset.sum_apply,b.jointHarmonic_eq_boundary _ _ _ hv]
    exact sum_uniformResiduePayoff i v
  have h := b.jointHarmonic_unique k H m F 1 hF (b.fullStep_one k H m) hB
  simpa only [F,Finset.sum_apply,Pi.one_apply] using congrFun h u

theorem jointHarmonic_cutoff_error (b : Base) {k H m : Nat} [NeZero m]
    (target : Fin k→ZMod m) (i : Fin k) (u : JointState k H m) (n : Nat) :
    let d := (H+1)*n
    |(b.jointHarmonic target i u:ℝ)-(b.jointCutMass target i u d:ℝ)|≤
      (1-((b.p:ℝ)^(H+1))⁻¹)^n := by
  let f : JointState k H m→ℚ := b.jointHarmonic target i
  let R := uniformResiduePayoff (H:=H) target i
  have h (v : JointState k H m) : |f v-absorbingReward R v|≤1 := by
    have hf := b.jointHarmonic_bounds target i v
    have hm := Nat.pos_of_ne_zero (NeZero.ne m)
    have hr : 0≤absorbingReward R v ∧ absorbingReward R v≤1 := by
      unfold absorbingReward
      split_ifs
      · exact uniformResiduePayoff_bounds hm target i v
      · exact ⟨le_rfl,zero_le_one⟩
    exact abs_le.mpr ⟨by linarith only [hf.1,hr.2],by linarith only [hf.2,hr.1]⟩
  let d := (H+1)*n
  have ho := b.joint_harmonic_approximation k H m n f R
    (b.jointHarmonic_eq_step target i) (b.jointHarmonic_eq_boundary target i) 1 h u
  change |f u-b.jointCutMass target i u d|≤_ at ho
  rw [mul_one] at ho
  change |(f u:ℝ)-(b.jointCutMass target i u d:ℝ)|≤_
  have hr := (Rat.cast_le (K:=ℝ)).mpr ho
  push_cast at hr
  exact hr

#print axioms jointHarmonic_unique
#print axioms jointHarmonic_cutoff_error
#print axioms jointHarmonic_mass_one
end RationalBase.Base

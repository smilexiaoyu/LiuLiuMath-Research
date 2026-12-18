import RBJointUniformAP
import RBArithmeticProgression

open scoped BigOperators

namespace RationalBase

theorem apOffset_same (Q Y : Nat) (hQ : 0<Q) : apOffset Q Y Y=0 := by
  have hh := (apOffset_characterizes Q Y Y 0 hQ).mp (by rw [Nat.add_zero])
  rw [Nat.zero_mod] at hh
  exact hh.symm

theorem apLength_same_aligned (Q Y J : Nat) (hQ : 0<Q) :
    apLength Q Y Y (Q*J)=J := by
  apply le_antisymm
  · apply Nat.le_of_not_gt
    intro he
    have hh := (apLength_iff Q Y Y (Q*J) J hQ).mp he
    rw [apOffset_same Q Y hQ,Nat.zero_add] at hh
    exact (lt_irrefl _ hh)
  · apply Nat.le_of_not_gt
    intro he
    have hh : Q*(apLength Q Y Y (Q*J))<Q*J := Nat.mul_lt_mul_of_pos_left he hQ
    have hh' := (apLength_iff Q Y Y (Q*J) (apLength Q Y Y (Q*J)) hQ).mpr (by
      rw [apOffset_same Q Y hQ,Nat.zero_add]; exact hh)
    exact (lt_irrefl _ hh')

theorem sum_on_exact_progression {E : Type*} [AddCommMonoid E] (F : Nat→E)
    (Q Y J : Nat) (hQ : 0<Q) :
    (∑ i ∈ (Finset.range (Q*J)).filter (fun i => (Y+i)%Q=Y%Q),F (Y+i)) =
      ∑ j ∈ Finset.range J,F (Y+Q*j) := by
  simpa only [apOffset_same Q Y hQ,Nat.add_zero,apLength_same_aligned Q Y J hQ] using
    ap_summation F Q Y Y (Q*J) hQ

namespace Base

def sampledTailCount (b : Base) (m y Q Y J : Nat) : Nat :=
  ((Finset.range J).filter (fun j => b.digitSum (Y+Q*j)%m=y%m)).card

theorem sampledTailCount_eq_progressionCount (b : Base) (m y Q Y J : Nat) (hQ : 0<Q) :
    b.sampledTailCount m y Q Y J=b.progressionCount Q m Y y Y (Q*J) := by
  classical
  unfold sampledTailCount progressionCount
  have h := sum_on_exact_progression
    (fun n => if b.digitSum n%m=y%m then (1:Nat) else 0) Q Y J hQ
  rw [←Finset.sum_filter,←Finset.sum_filter,Finset.filter_filter] at h
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  exact h.symm

theorem tail_progression_joint_bound (b : Base) (hc : Nat.Coprime b.p b.q) (m : Nat) (hm : 0<m) :
    ∃ η C : ℝ,0<η ∧ η≤1/2 ∧ 0≤C ∧ ∀ d Y y J : Nat,
      |(b.sampledTailCount m y (b.q^d) Y J:ℝ)-(J:ℝ)/(m:ℝ)|≤
        C*(((b.q^d)*J:Nat):ℝ)^(1-η) := by
  obtain ⟨η,C,hη,hη',hC,h⟩ := b.gelfond_uniform_progression_modulus hc m hm
  refine ⟨η,C,hη,hη',hC,fun d Y y J=>?_⟩
  by_cases hJ : J=0
  · subst J
    have hp : 0≤((b.q^d*0:Nat):ℝ)^(1-η) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    simpa only [sampledTailCount,Finset.range_zero,Finset.filter_empty,Finset.card_empty,
      Nat.cast_zero,zero_div,sub_zero,abs_zero] using mul_nonneg hC hp
  let Q := b.q^d
  have hQ : 0<Q := Nat.pow_pos b.q_pos
  have hQA : Nat.Coprime Q (b.p-b.q) :=
    ((Nat.coprime_sub_self_right (Nat.le_of_lt b.qltp)).mpr hc.symm).pow_left d
  have hg : b.progressionObstruction Q m=1 := by
    apply Nat.eq_one_of_dvd_one
    have d1 : b.progressionObstruction Q m ∣ Q := Nat.gcd_dvd_left _ _
    have d2 : b.progressionObstruction Q m ∣ b.p-b.q := dvd_trans
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    simpa only [hQA] using Nat.dvd_gcd d1 d2
  have hh := h Q Y y Y (Q*J) hQ (Nat.mul_pos hQ (Nat.pos_of_ne_zero hJ))
  rw [gelfondMainReal,hg,Nat.mod_one,Nat.cast_one,one_mul] at hh
  have hQ' : (Q:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ)
  have hm' : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have eq : ((Q*J:Nat):ℝ)/((Q:ℝ)*(m:ℝ))=(J:ℝ)/(m:ℝ) := by
    rw [Nat.cast_mul]; field_simp
  rw [eq,←b.sampledTailCount_eq_progressionCount m y Q Y J hQ] at hh
  simpa only [Nat.mod_one,ite_true] using hh

#print axioms tail_progression_joint_bound
end Base
end RationalBase

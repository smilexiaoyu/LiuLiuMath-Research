import RBJointBadMass
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace RationalBase.Base

theorem true_joint_count_cut_bound (b : Base) (hc : Nat.Coprime b.p b.q) (m : Nat) (hm : 0<m) :
    ∃ η C : ℝ,0<η ∧ η≤1/2 ∧ 0≤C ∧
    ∀ (k H : Nat) (u : JointState k H m) (target : Fin k→ZMod m) (i : Fin k) (n X L : Nat),
      let d := (H+1)*n
      b.p^d≤L →
      |(b.jointCount u target X L:ℝ)-(L:ℝ)*(b.jointCutMass target i u d:ℝ)| ≤
       C*(b.p:ℝ)^d*(L:ℝ)^(1-η) + (L:ℝ)*(1-((b.p:ℝ)^(H+1))⁻¹)^n := by
  classical
  obtain ⟨η,C,hη,hη',hC,h⟩ := b.joint_good_class_count_estimate hc m hm
  refine ⟨η,2*C+1,hη,hη',by positivity,fun k H u target i n X L hPL=>?_⟩
  let d := (H+1)*n
  let P := b.p^d
  let Q := b.q^d
  let e := 1-η
  have hP : 0<P := Nat.pow_pos b.p_pos
  have hPr : 0<(P:ℝ) := Nat.cast_pos.mpr hP
  have hL0 : 0<(L:ℝ) := Nat.cast_pos.mpr (hP.trans_le hPL)
  have hL1 : (1:ℝ)≤L := Nat.one_le_cast.mpr (hP.trans_le hPL)
  have he0 : 0≤e := by dsimp [e]; linarith
  have he1 : e≤1 := by dsimp [e]; linarith
  let c (w : Fin P) : ℝ := (b.jointClassCount u target d w.val X L:ℝ)
  let β (w : Fin P) : ℝ := b.jointClassMass u target d w.val i
  let D (w : Fin P) : ℝ := if jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d w.val) u) then 0 else 1
  let B := (2*C+1)*(L:ℝ)^e
  have hLpow : (1:ℝ)≤(L:ℝ)^e := Real.one_le_rpow hL1 he0
  have hB1 : 1≤B := by
    unfold B
    exact (by simpa only [one_mul] using
      mul_le_mul (show (1:ℝ)≤2*C+1 by linarith) hLpow zero_le_one (by positivity))
  have point (w : Fin P) : |c w-β w*((L:ℝ)/(P:ℝ))| ≤ B + ((L:ℝ)/(P:ℝ))*D w := by
    let J := apLength P w.val X L
    have hround : |(J:ℝ)-(L:ℝ)/(P:ℝ)|≤1 := apLength_error P w.val X L hP
    have hJ : (J:ℝ)≤(L:ℝ)/(P:ℝ)+1 := by
      have h1 := (abs_le.mp hround).2
      linarith only [h1]
    by_cases hw : jointAbsorbed (b.stoppingRun k H m (b.lowDigitList d w.val) u)
    · change |c w-β w*((L:ℝ)/(P:ℝ))| ≤ B+((L:ℝ)/(P:ℝ))*(if jointAbsorbed _ then 0 else 1)
      simp only [hw,ite_true,mul_zero,add_zero]
      have hβ : β w=classReferenceProbability target (b.jointRun k H m (b.lowDigitList d w.val) u).2 i := by
        unfold β jointClassMass
        simp only [hw,ite_true]
      have hb : 0≤β w ∧ β w≤1 := by
        rw [hβ]
        unfold classReferenceProbability
        split_ifs
        · exact ⟨inv_nonneg.mpr (Nat.cast_nonneg _),inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hm)⟩
        · exact ⟨le_rfl,zero_le_one⟩
      have h1 : |c w-β w*(J:ℝ)|≤C*((Q*J:Nat):ℝ)^e := by
        rw [hβ]
        exact h k H u target d w.val X L i w.isLt hw
      have hspan : ((Q*J:Nat):ℝ)≤2*(L:ℝ) := b.real_tail_span_le_twice d X L w.val hPL
      have hspan' : ((Q*J:Nat):ℝ)^e≤2*(L:ℝ)^e := by
        calc
          _ ≤ (2*(L:ℝ))^e := Real.rpow_le_rpow (Nat.cast_nonneg _) hspan he0
          _ = (2:ℝ)^e*(L:ℝ)^e := Real.mul_rpow (by norm_num) (le_of_lt hL0)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) he1).trans_eq (Real.rpow_one _))
            (Real.rpow_nonneg (le_of_lt hL0) _)
      have hrem : |β w*(J:ℝ)-β w*((L:ℝ)/(P:ℝ))|≤1 := by
        rw [←mul_sub,abs_mul,abs_of_nonneg hb.1]
        exact (mul_le_mul hb.2 hround (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
      calc
        _ ≤ |c w-β w*(J:ℝ)|+|β w*(J:ℝ)-β w*((L:ℝ)/(P:ℝ))| := abs_sub_le _ _ _
        _ ≤ C*(2*(L:ℝ)^e)+1 :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left hspan' hC)) hrem
        _ ≤ _ := by unfold B; rw [add_mul,one_mul]; nlinarith only [hLpow]
    · have hZ : β w=0 := by unfold β jointClassMass; simp only [hw,ite_false]
      have hD : D w=1 := by unfold D; simp only [hw,ite_false]
      rw [hZ,hD,zero_mul,sub_zero,abs_of_nonneg (Nat.cast_nonneg _),mul_one]
      have hj : c w≤J := by
        unfold c J P
        exact_mod_cast b.jointClassCount_le_apLength u target d w.val X L w.isLt
      exact hj.trans (hJ.trans (by linarith only [hB1]))
  have ht1 : (b.jointCount u target X L:ℝ)=∑ w : Fin P,c w := by
    unfold c P
    exact_mod_cast (b.sum_true_residue_classes u target d X L).symm
  have ht2 : (L:ℝ)*(b.jointCutMass target i u d:ℝ)=
      ∑ w : Fin P,β w*((L:ℝ)/(P:ℝ)) := by
    rw [b.jointCutMass_classMass hc target i u d,←mul_assoc,←div_eq_mul_inv]
    unfold β P
    rw [Nat.cast_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [mul_comm]
  rw [ht1,ht2,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ w : Fin P,|c w-β w*((L:ℝ)/(P:ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Fin P,(B+((L:ℝ)/(P:ℝ))*D w) := Finset.sum_le_sum (fun w _=>point w)
    _ = (P:ℝ)*B+(L:ℝ)*((P:ℝ)⁻¹*∑ w : Fin P,D w) := by
      have hconst : (∑ _w : Fin P,B)=(P:ℝ)*B := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [Finset.sum_add_distrib,hconst,
        ←Finset.mul_sum (Finset.univ : Finset (Fin P)) D ((L:ℝ)/(P:ℝ)),
        div_eq_mul_inv,mul_assoc]
    _ ≤ _ := by
      have hbad := b.actual_bad_class_weight hc u n
      have hbad' : (P:ℝ)⁻¹*(∑ w : Fin P,D w) ≤ (1-((b.p:ℝ)^(H+1))⁻¹)^n := by
        simpa only [P,Nat.cast_pow,D] using hbad
      apply add_le_add _ (mul_le_mul_of_nonneg_left hbad' (le_of_lt hL0))
      unfold B P
      rw [Nat.cast_pow]
      exact le_of_eq (by ring)

#print axioms true_joint_count_cut_bound
end RationalBase.Base

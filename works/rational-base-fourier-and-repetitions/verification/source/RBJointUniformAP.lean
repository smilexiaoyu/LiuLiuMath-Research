import RBGelfondFinal
import RBRootGeometric

open scoped BigOperators
namespace RationalBase.Base

/-- Root phases have a progression error bounded uniformly even when
the progression modulus varies. This is needed for H=q^r in joint frequencies. -/
theorem root_resonant_progression_bound (b : Base) (hc : Nat.Coprime b.p b.q)
    (u : ℂ) (hu : ‖u‖=1) (m : Nat) (hm : 0<m) (hm' : u^m=1)
    (hr : u^(b.p-b.q)=1) (H A X L : Nat) (hH : 0<H) :
    ‖b.progressionTwist u H A X L-b.progressionMain u H A L‖≤m := by
  classical
  rw [progressionMain,b.resonant_progression_geometric u H A X L hH hr]
  by_cases hz : u^H=1
  · simp only [hr,hz,and_self,ite_true,(b.resonant_progression_ratio_one_iff hc u H hr).mpr hz]
    have he : u^(b.q*(X+apOffset H A X))=u^(b.q*A) := by
      rw [Nat.mul_comm b.q (X+apOffset H A X),Nat.mul_comm b.q A,pow_mul,pow_mul]
      exact congrArg (fun x : ℂ => x^b.q)
        (phase_for_same_mod H (X+apOffset H A X) A hz (congruent_apOffset H A X hH))
    rw [he,←mul_sub,norm_mul,norm_pow,hu,one_pow,one_mul]
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    have hE : ((apLength H A X L:ℕ):ℂ)-((L:ℕ):ℂ)/((H:ℕ):ℂ) =
      Complex.ofReal ((apLength H A X L:ℝ)-(L:ℝ)/(H:ℝ)) := by push_cast; rfl
    have nr := Complex.norm_real ((apLength H A X L:ℝ)-(L:ℝ)/(H:ℝ))
    have hb : ‖(apLength H A X L:ℝ)-(L:ℝ)/(H:ℝ)‖≤1 := by
      simpa only [Real.norm_eq_abs] using apLength_error H A X L hH
    exact ((congrArg norm hE).trans_le (nr.trans_le hb)).trans (Nat.one_le_cast.mpr hm)
  · have hrn : u^(b.q*H)≠1 := fun h => hz ((b.resonant_progression_ratio_one_iff hc u H hr).mp h)
    simp only [hz,hr,and_false,ite_false,sub_zero,norm_mul,norm_pow,hu,one_pow,one_mul]
    have h : (u^(b.q*H))^m=1 := by rw [←pow_mul,Nat.mul_comm (b.q*H),pow_mul,hm',one_pow]
    exact finite_root_geometric_bound _ (by rw [norm_pow,hu,one_pow]) hm h hrn _

theorem root_progression_error_fully_uniform (b : Base) (hc : Nat.Coprime b.p b.q)
    (m : Nat) (hm : 0<m) (u : ℂ) (hu : ‖u‖=1) (hm' : u^m=1) :
    HasFamilySaving (fun _ : Unit => fun t : PosModulus×Nat×Nat => fun X L =>
      b.progressionTwist u t.1.val t.2.1 X L-b.progressionMain u t.1.val t.2.1 L) := by
  classical
  by_cases hr : u^(b.p-b.q)=1
  · refine ⟨1/2,by norm_num,le_rfl,fun _ => ⟨m,Nat.cast_nonneg _,fun t X L hL => ?_⟩⟩
    have h0 : (1:ℝ)≤(L:ℝ)^(1-1/2:ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hL) (by norm_num)
    have h := b.root_resonant_progression_bound hc u hu m hm hm' hr t.1.val t.2.1 X L t.1.property
    exact h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg m))
  · obtain ⟨c,C,hc0,hC,h⟩ := b.nonresonant_progression_fourier hc
    let δ := c*‖1-u^(b.p-b.q)‖^2
    let η := min δ (1/2:ℝ)
    have hp : 0<‖1-u^(b.p-b.q)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hr))
    have hδ : 0<δ := mul_pos hc0 (pow_pos hp _)
    refine ⟨η,lt_min hδ (by norm_num),min_le_right _ _,
      fun _ => ⟨C,le_of_lt hC,fun t X L hL => ?_⟩⟩
    have hb := h u hu t.1.val t.2.1 X L t.1.property hL
    have hs : 1-δ≤1-η := sub_le_sub_left (min_le_left _ _) _
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hL) hs) (le_of_lt hC))
    simpa only [progressionMain,hr,false_and,ite_false,sub_zero,progressionTwist] using hb

theorem gelfond_uniform_progression_modulus (b : Base) (hc : Nat.Coprime b.p b.q) (m : Nat) (hm : 0<m) :
    ∃ η C : ℝ,0<η ∧ η≤1/2 ∧ 0≤C ∧ ∀ H A y X L : Nat,0<H → 0<L →
      |(b.progressionCount H m A y X L:ℝ)-b.gelfondMainReal H m A y L|≤C*(L:ℝ)^(1-η) := by
  classical
  let z := primitiveFrequencyRoot m
  let T := PosModulus×Nat×Nat
  let f (j : Nat) (_ : Unit) (t : T) (X L : Nat) :=
    z^(-(t.2.2:Int)*(j:Int))*
      (b.progressionTwist (z^j) t.1.val t.2.1 X L-b.progressionMain (z^j) t.1.val t.2.1 L)
  have hz : IsPrimitiveRoot z m := primitiveFrequencyRoot_isPrimitive m hm
  have hf (j : Nat) : HasFamilySaving (f j) := by
    have hnorm : ‖z^j‖=1 := by rw [norm_pow,show ‖z‖=1 from primitiveFrequencyRoot_norm _,one_pow]
    have hm' : (z^j)^m=1 := by rw [←pow_mul,Nat.mul_comm j m,pow_mul,hz.pow_eq_one,one_pow]
    exact (b.root_progression_error_fully_uniform hc m hm (z^j) hnorm hm').multiply
      (fun _ t => z^(-(t.2.2:Int)*(j:Int)))
      (fun _ => ⟨1,zero_le_one,fun _ => le_of_eq (root_coeff_norm_one m _)⟩)
  have hsum := HasFamilySaving.sum (Finset.range m) f (fun j _ => hf j)
  have hs := hsum.multiply (fun _ _ => (m:ℂ)⁻¹) (fun _ => ⟨‖(m:ℂ)⁻¹‖,norm_nonneg _,fun _ => le_rfl⟩)
  obtain ⟨η,hη,hη',h⟩ := hs
  obtain ⟨C,hC,h⟩ := h ()
  refine ⟨η,C,hη,hη',hC,fun H A y X L hH hL=>?_⟩
  have he := h (⟨H,hH⟩,A,y) X L hL
  simp only [f,mul_sub,Finset.sum_sub_distrib] at he
  -- The exterior multiplication distributes over the two characters sums.
  rw [←b.progressionCount_fourier_formula H m A y X L hm hz,
      b.progressionMain_average H m A y L hm hz] at he
  have hp : (if y%(b.progressionObstruction H m)=(b.q*A)%(b.progressionObstruction H m)
      then ((b.progressionObstruction H m:Nat):ℂ)*L/(H*m:Nat) else 0) =
      Complex.ofReal (b.gelfondMainReal H m A y L) := by
    unfold gelfondMainReal
    split_ifs <;> push_cast <;> rfl
  rw [hp,show (b.progressionCount H m A y X L:ℂ)=Complex.ofReal (b.progressionCount H m A y X L:ℝ) by simp,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  exact he

#print axioms gelfond_uniform_progression_modulus
end RationalBase.Base

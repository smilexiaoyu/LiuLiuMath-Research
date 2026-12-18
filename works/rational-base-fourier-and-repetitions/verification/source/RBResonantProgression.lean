import RBArithmeticProgression
import RBResonance
import RBGeomFilter
import RBUniformSaving

open scoped BigOperators

namespace RationalBase.Base

noncomputable def progressionTwist (b : Base) (u : ℂ) (H A X L : Nat) : ℂ :=
  ∑ i ∈ (Finset.range L).filter (fun i => (X+i)%H=A%H),u^(b.digitSum (X+i))

theorem resonant_progression_ratio_one_iff (b : Base) (hc : Nat.Coprime b.p b.q)
    (u : ℂ) (H : Nat) (hr : u^(b.p-b.q)=1) :
    u^(b.q*H)=1 ↔ u^H=1 := by
  rw [Nat.mul_comm b.q H,pow_mul]
  constructor
  · intro h
    have h' : (u^H)^(b.p-b.q)=1 := by
      rw [←pow_mul,Nat.mul_comm H,pow_mul,hr,one_pow]
    have hcop : Nat.Coprime b.q (b.p-b.q) :=
      (Nat.coprime_sub_self_right (Nat.le_of_lt b.qltp)).mpr hc.symm
    have hd : orderOf (u^H)∣Nat.gcd b.q (b.p-b.q) :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h) (orderOf_dvd_iff_pow_eq_one.mpr h')
    rw [hcop] at hd
    have hh := orderOf_dvd_iff_pow_eq_one.mp hd
    rwa [pow_one] at hh
  · intro hz
    rw [hz,one_pow]

theorem phase_for_same_mod {u : ℂ} (H n A : Nat) (hu : u^H=1) (h : n%H=A%H) :
    u^n=u^A := by
  have he (n : Nat) : u^n=u^(n%H) := by
    conv => lhs; rw [← Nat.mod_add_div n H,pow_add,pow_mul,hu,one_pow,mul_one]
  rw [he n,he A,h]

theorem resonant_progression_geometric (b : Base)
    (u : ℂ) (H A X L : Nat) (hH : 0<H) (hr : u^(b.p-b.q)=1) :
    b.progressionTwist u H A X L =
      u^(b.q*(X+apOffset H A X))*
        ∑ k ∈ Finset.range (apLength H A X L),(u^(b.q*H))^k := by
  unfold progressionTwist
  rw [ap_summation (fun n => u^(b.digitSum n)) H A X L hH,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [b.resonant_unfold u hr,Nat.mul_add,show b.q*(H*k)=(b.q*H)*k by ring,
    pow_add,pow_mul u (b.q*H) k]

theorem resonant_progression_error_bounded (b : Base) (hc : Nat.Coprime b.p b.q)
    (u : ℂ) (hu : ‖u‖=1) (H : Nat) (hH : 0<H) (hr : u^(b.p-b.q)=1) :
    ∃ C : ℝ,0≤C ∧ ∀ A X L : Nat,
      ‖b.progressionTwist u H A X L-(if u^H=1 then u^(b.q*A)*((L:ℂ)/(H:ℂ)) else 0)‖≤C := by
  classical
  by_cases hz : u^H=1
  · refine ⟨1,zero_le_one,fun A X L=>?_⟩
    simp only [hz,ite_true]
    rw [b.resonant_progression_geometric u H A X L hH hr,
      (b.resonant_progression_ratio_one_iff hc u H hr).mpr hz]
    have he : u^(b.q*(X+apOffset H A X))=u^(b.q*A) := by
      rw [Nat.mul_comm b.q (X+apOffset H A X),Nat.mul_comm b.q A,pow_mul,pow_mul]
      exact congrArg (fun x : ℂ => x^b.q)
        (phase_for_same_mod H (X+apOffset H A X) A hz (congruent_apOffset H A X hH))
    rw [he,←mul_sub,norm_mul,norm_pow,hu,one_pow,one_mul]
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    change ‖((apLength H A X L:ℕ):ℂ)-((L:ℕ):ℂ)/((H:ℕ):ℂ)‖≤1
    have hE : ((apLength H A X L:ℕ):ℂ)-((L:ℕ):ℂ)/((H:ℕ):ℂ) =
      Complex.ofReal ((apLength H A X L:ℝ)-(L:ℝ)/(H:ℝ)) := by push_cast; rfl
    have nr := Complex.norm_real ((apLength H A X L:ℝ)-(L:ℝ)/(H:ℝ))
    have hb : ‖(apLength H A X L:ℝ)-(L:ℝ)/(H:ℝ)‖≤1 := by
      simpa only [Real.norm_eq_abs] using apLength_error H A X L hH
    exact (congrArg norm hE).trans_le (nr.trans_le hb)
  · have hrn : u^(b.q*H)≠1 := fun h => hz ((b.resonant_progression_ratio_one_iff hc u H hr).mp h)
    refine ⟨2/‖u^(b.q*H)-1‖,by positivity,fun A X L=>?_⟩
    simp only [hz,ite_false,sub_zero]
    rw [b.resonant_progression_geometric u H A X L hH hr,norm_mul,norm_pow,hu,one_pow,one_mul]
    exact bounded_geometric_sum _ (by rw [norm_pow,hu,one_pow]) hrn _

theorem resonant_progression_error (b : Base) (hc : Nat.Coprime b.p b.q)
    (u : ℂ) (hu : ‖u‖=1) (H A : Nat) (hH : 0<H) (hr : u^(b.p-b.q)=1) :
    HasUniformSaving (fun X L=>b.progressionTwist u H A X L-
      if u^H=1 then u^(b.q*A)*((L:ℂ)/(H:ℂ)) else 0) := by
  obtain ⟨C,hC,h⟩ := b.resonant_progression_error_bounded hc u hu H hH hr
  exact HasUniformSaving.of_bounded hC (fun X L _=>h A X L)

#print axioms resonant_progression_error
end RationalBase.Base

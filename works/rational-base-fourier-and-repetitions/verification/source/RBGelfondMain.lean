import RBGelfondFormula
import RBProgressionFourier
import RBResonantMain

open scoped BigOperators

namespace RationalBase.Base

noncomputable def progressionMain (b : Base) (u : ℂ) (H A L : Nat) : ℂ :=
  if u^(b.p-b.q)=1 ∧ u^H=1 then u^(b.q*A)*((L:ℂ)/(H:ℂ)) else 0

theorem progressionTwist_main_error (b : Base) (hc : Nat.Coprime b.p b.q)
    (u : ℂ) (hu : ‖u‖=1) (H A : Nat) (hH : 0<H) :
    HasUniformSaving (fun X L => b.progressionTwist u H A X L-b.progressionMain u H A L) := by
  classical
  by_cases hr : u^(b.p-b.q)=1
  · simpa only [progressionMain,hr,true_and] using b.resonant_progression_error hc u hu H A hH hr
  · obtain ⟨c,C,hc0,hC,h⟩ := b.nonresonant_progression_fourier hc
    have hp : 0<‖1-u^(b.p-b.q)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hr))
    refine HasUniformSaving.of_cut_exponent (η:=c*‖1-u^(b.p-b.q)‖^2)
      (mul_pos hc0 (pow_pos hp _)) (le_of_lt hC) (fun X L hL => ?_)
    simpa only [progressionMain,hr,false_and,ite_false,sub_zero,progressionTwist] using h u hu H A X L hH hL

theorem progressionMain_average (b : Base) (H m A y L : Nat) (hm : 0<m)
    {z : ℂ} (hz : IsPrimitiveRoot z m) :
    (m:ℂ)⁻¹*∑ j ∈ Finset.range m, z^(-(y:Int)*(j:Int))*b.progressionMain (z^j) H A L =
      if y%(b.progressionObstruction H m)=(b.q*A)%(b.progressionObstruction H m)
      then ((b.progressionObstruction H m:Nat):ℂ)*L/(H*m:Nat) else 0 := by
  classical
  let g := b.progressionObstruction H m
  have nz := hz.ne_zero (Nat.ne_of_gt hm)
  have hh (j : Nat) :
      z^(-(y:Int)*(j:Int))*b.progressionMain (z^j) H A L =
        if (z^j)^H=1 ∧ (z^j)^(b.p-b.q)=1
        then (z^(((b.q*A:Nat):Int)-(y:Int)))^(j:Int)*((L:ℂ)/(H:ℂ)) else 0 := by
    by_cases hh : (z^j)^H=1 ∧ (z^j)^(b.p-b.q)=1
    · simp only [progressionMain,hh.1,hh.2,true_and,ite_true]
      rw [←mul_assoc,←pow_mul,←zpow_natCast,←zpow_mul,←zpow_add₀ nz]
      congr 1
      congr 1
      push_cast
      ring
    · have h0 : ¬((z^j)^(b.p-b.q)=1 ∧ (z^j)^H=1) := fun j => hh ⟨j.2,j.1⟩
      simp only [progressionMain,hh,h0,ite_false,mul_zero]
  simp_rw [hh,←Finset.sum_filter]
  rw [←Finset.sum_mul]
  have eq (j : Nat) :
      (z^(((b.q*A:Nat):Int)-(y:Int)))^(j:Int) = z^((((b.q*A:Nat):Int)-(y:Int))*(j:Int)) :=
    (zpow_mul _ _ _).symm
  simp_rw [eq]
  rw [primitive_resonances_sum hm hz H (b.p-b.q)]
  change ( (m:ℂ)⁻¹*((if (g:Int)∣((b.q*A:Nat):Int)-(y:Int) then (g:ℂ) else 0)*((L:ℂ)/(H:ℂ))) ) = _
  have hd : ((g:Int)∣((b.q*A:Nat):Int)-(y:Int)) ↔ y%g=(b.q*A)%g := by
    rw [←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
    rfl
  simp only [hd]
  split_ifs <;> push_cast <;> ring

#print axioms progressionTwist_main_error
#print axioms progressionMain_average
end RationalBase.Base

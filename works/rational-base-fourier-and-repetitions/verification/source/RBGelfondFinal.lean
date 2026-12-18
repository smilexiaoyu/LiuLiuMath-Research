import RBGelfondMain
import RBFamilySaving

open scoped BigOperators

namespace RationalBase.Base

abbrev PosModulus := {H : Nat // 0<H}

theorem progressionTwist_main_error_family (b : Base) (hc : Nat.Coprime b.p b.q)
    (u : ℂ) (hu : ‖u‖=1) :
    HasFamilySaving (fun H : PosModulus => fun t : Nat×Nat => fun X L =>
      b.progressionTwist u H.val t.1 X L-b.progressionMain u H.val t.1 L) := by
  classical
  by_cases hr : u^(b.p-b.q)=1
  · refine ⟨1/2,by norm_num,le_rfl,fun H => ?_⟩
    obtain ⟨C,hC,h⟩ := b.resonant_progression_error_bounded hc u hu H.val H.property hr
    refine ⟨C,hC,fun t X L hL => ?_⟩
    have h0 : (1:ℝ)≤(L:ℝ)^(1-1/2:ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hL) (by norm_num)
    calc
      _ ≤ C := by simpa only [progressionMain,hr,true_and] using h t.1 X L
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left h0 hC
  · obtain ⟨c,C,hc0,hC,h⟩ := b.nonresonant_progression_fourier hc
    let δ := c*‖1-u^(b.p-b.q)‖^2
    let η := min δ (1/2:ℝ)
    have hp : 0<‖1-u^(b.p-b.q)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hr))
    have hδ : 0<δ := mul_pos hc0 (pow_pos hp _)
    refine ⟨η,lt_min hδ (by norm_num),min_le_right _ _,fun H => ⟨C,le_of_lt hC,fun t X L hL => ?_⟩⟩
    have hb := h u hu H.val t.1 X L H.property hL
    have hs : 1-δ≤1-η := sub_le_sub_left (min_le_left _ _) _
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hL) hs) (le_of_lt hC))
    simpa only [progressionMain,hr,false_and,ite_false,sub_zero,progressionTwist] using hb

noncomputable def gelfondMainReal (b : Base) (H m A y L : Nat) : ℝ :=
  if y%(b.progressionObstruction H m)=(b.q*A)%(b.progressionObstruction H m)
  then (b.progressionObstruction H m:ℝ)*L/((H:ℝ)*(m:ℝ)) else 0

theorem gelfond_error_family (b : Base) (hc : Nat.Coprime b.p b.q) (m : Nat) (hm : 0<m) :
    HasFamilySaving (fun H : PosModulus => fun t : Nat×Nat => fun X L =>
      Complex.ofReal ((b.progressionCount H.val m t.1 t.2 X L:ℝ)-b.gelfondMainReal H.val m t.1 t.2 L)) := by
  classical
  let z := primitiveFrequencyRoot m
  let f (j : Nat) (H : PosModulus) (t : Nat×Nat) (X L : Nat) :=
    z^(-(t.2:Int)*(j:Int))*
      (b.progressionTwist (z^j) H.val t.1 X L-b.progressionMain (z^j) H.val t.1 L)
  have hz := primitiveFrequencyRoot_isPrimitive m hm
  have hf (j : Nat) : HasFamilySaving (f j) := by
    have hnorm : ‖z^j‖=1 := by rw [norm_pow,show ‖z‖=1 from primitiveFrequencyRoot_norm _,one_pow]
    exact (b.progressionTwist_main_error_family hc (z^j) hnorm).multiply
      (fun _ t => z^(-(t.2:Int)*(j:Int)))
      (fun _ => ⟨1,zero_le_one,fun _ => le_of_eq (root_coeff_norm_one m _)⟩)
  have hsum := HasFamilySaving.sum (Finset.range m) f (fun j _ => hf j)
  have hs := hsum.multiply (fun _ _ => (m:ℂ)⁻¹)
      (fun _ => ⟨‖(m:ℂ)⁻¹‖,norm_nonneg _,fun _ => le_rfl⟩)
  have hEq : (fun (H : PosModulus) (t : Nat×Nat) (X L : Nat) =>
      (m:ℂ)⁻¹ * ∑ j ∈ Finset.range m,f j H t X L) =
    (fun H : PosModulus => fun t : Nat×Nat => fun X L =>
      Complex.ofReal ((b.progressionCount H.val m t.1 t.2 X L:ℝ)-b.gelfondMainReal H.val m t.1 t.2 L)) := by
    funext H t X L
    simp only [f,mul_sub,Finset.sum_sub_distrib]
    rw [←b.progressionCount_fourier_formula H.val m t.1 t.2 X L hm hz,
      b.progressionMain_average H.val m t.1 t.2 L hm hz]
    unfold gelfondMainReal
    split_ifs <;> push_cast <;> rfl
  rwa [hEq] at hs

/-- Quantitative Corollary 4.1 on integer endpoints. Importantly the
exponent is selected before the progression modulus H. -/
theorem gelfond_integer_intervals (b : Base) (hc : Nat.Coprime b.p b.q) (m : Nat) (hm : 0<m) :
    ∃ η : ℝ,0<η ∧ η≤1/2 ∧ ∀ H : Nat,0<H → ∃ C : ℝ,0≤C ∧ ∀ A y X L : Nat,
      0<L → |(b.progressionCount H m A y X L:ℝ)-b.gelfondMainReal H m A y L|≤C*(L:ℝ)^(1-η) := by
  obtain ⟨η,hη,hη',h⟩ := b.gelfond_error_family hc m hm
  refine ⟨η,hη,hη',fun H hH => ?_⟩
  obtain ⟨C,hC,f⟩ := h ⟨H,hH⟩
  refine ⟨C,hC,fun A y X L hL => ?_⟩
  have hf := f (A,y) X L hL
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hf

#print axioms gelfond_integer_intervals
end RationalBase.Base

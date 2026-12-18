import RBJointCutBound
import RBJointDepth
import RBJointLaw
import RBGelfondReal

namespace RationalBase.Base

theorem joint_count_rate_nat (b : Base) (hc : Nat.Coprime b.p b.q) (m H : Nat) [NeZero m] :
    ∃ δ C : ℝ,0<δ ∧ δ≤1/2 ∧ 0≤C ∧
      ∀ (k : Nat) (u : JointState k H m) (target : Fin k→ZMod m) (i : Fin k)
      (X L : Nat),0<L →
      |(b.jointCount u target X L:ℝ)-(L:ℝ)*(b.jointHarmonic target i u:ℝ)|≤
        C*(L:ℝ)^(1-δ) := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hp : 1<b.p := by
    have h₁ := b.q_pos
    have h₂ := b.qltp
    omega
  obtain ⟨η,C,hη,hη',hC,h⟩ := b.true_joint_count_cut_bound hc m hm
  let a := 1-((b.p:ℝ)^(H+1))⁻¹
  have hP : (1:ℝ)<(b.p:ℝ)^(H+1) := one_lt_pow₀ (by exact_mod_cast hp) (by omega)
  have hA : 0<a := sub_pos.mpr (inv_lt_one_of_one_lt₀ hP)
  have hA' : a<1 := sub_lt_self _ (inv_pos.mpr (by linarith))
  obtain ⟨δ,hδ,hδ',hN⟩ := joint_choose_depth b.p (H+1) hp (by omega) η a hη hη' hA hA'
  refine ⟨δ,C+2*a⁻¹,hδ,by linarith,by positivity,fun k u target i X L hL => ?_⟩
  obtain ⟨n,hn,h1,h2⟩ := hN L hL
  let d := (H+1)*n
  let W := (b.jointCount u target X L:ℝ)
  let B := (L:ℝ)*(b.jointCutMass target i u d:ℝ)
  let F := (L:ℝ)*(b.jointHarmonic target i u:ℝ)
  have hr1 : |W-B|≤C*(b.p:ℝ)^d*(L:ℝ)^(1-η)+(L:ℝ)*a^n := h k H u target i n X L hn
  have hr2 : |B-F|≤(L:ℝ)*a^n := by
    unfold B F
    rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (b.jointHarmonic_cutoff_error target i u n) (Nat.cast_nonneg _)
  have h2mul : (L:ℝ)*a^n ≤ a⁻¹*(L:ℝ)^(1-δ) := by
    calc
      _ ≤ (L:ℝ)*(a⁻¹*(L:ℝ)^(-δ)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = a⁻¹*((L:ℝ)^(1:ℝ)*(L:ℝ)^(-δ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [←Real.rpow_add (Nat.cast_pos.mpr hL),sub_eq_add_neg]
  calc
    _ ≤ |W-B|+|B-F| := abs_sub_le _ _ _
    _ ≤ C*((b.p:ℝ)^d*(L:ℝ)^(1-η))+(L:ℝ)*a^n+(L:ℝ)*a^n := by
      exact add_le_add (by simpa only [mul_assoc] using hr1) hr2
    _ ≤ C*(L:ℝ)^(1-δ)+a⁻¹*(L:ℝ)^(1-δ)+a⁻¹*(L:ℝ)^(1-δ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hC) h2mul) h2mul
    _ = _ := by ring

noncomputable def jointCountReal (b : Base) {k H m : Nat} (u : JointState k H m)
    (target : Fin k→ZMod m) (X L : ℝ) : Nat := by
  classical
  exact ((Finset.Ico ⌈X⌉₊ ⌈X+L⌉₊).filter (fun n=>b.jointPatternAt u target n)).card

theorem jointCountReal_as_nat (b : Base) {k H m : Nat} (u : JointState k H m)
    (target : Fin k→ZMod m) (X L : ℝ) :
    b.jointCountReal u target X L =
      b.jointCount u target ⌈X⌉₊ (⌈X+L⌉₊-⌈X⌉₊) := by
  classical
  unfold jointCountReal jointCount
  symm
  let a := ⌈X⌉₊
  let d := ⌈X+L⌉₊
  apply Finset.card_bij (fun j _ => a+j)
  · intro j hj
    obtain ⟨hk,hq⟩ := Finset.mem_filter.mp hj
    have hlt : j<d-a := Finset.mem_range.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hq⟩
  · intro j _ k _ h
    exact Nat.add_left_cancel h
  · intro j hj
    obtain ⟨hj0,hj1⟩ := Finset.mem_filter.mp hj
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hj0
    have hs : a+(j-a)=j := by omega
    refine ⟨j-a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,hs⟩
    rwa [hs]

theorem joint_count_rate_real (b : Base) (hc : Nat.Coprime b.p b.q) (m H : Nat) [NeZero m] :
    ∃ δ C : ℝ,0<δ ∧ δ≤1/2 ∧ 0≤C ∧
      ∀ (k : Nat) (u : JointState k H m) (target : Fin k→ZMod m) (i : Fin k)
      (X L : ℝ),0≤X → 2≤L →
      |(b.jointCountReal u target X L:ℝ)-L*(b.jointHarmonic target i u:ℝ)|≤C*L^(1-δ) := by
  obtain ⟨δ,C,hδ,hδ',hC,h⟩ := b.joint_count_rate_nat hc m H
  refine ⟨δ,2*C+1,hδ,hδ',by positivity,fun k u target i X L hX hL => ?_⟩
  let N := ⌈X+L⌉₊-⌈X⌉₊
  let Y := (b.jointCountReal u target X L:ℝ)
  let f := (b.jointHarmonic target i u:ℝ)
  obtain ⟨hn,hN2,hN1⟩ := ceil_interval_count_error X L hX hL
  obtain ⟨hf0,hf1⟩ := b.jointHarmonic_bounds target i u
  have hf0' : 0≤f := by unfold f; exact_mod_cast hf0
  have hf1' : f≤1 := by unfold f; exact_mod_cast hf1
  have h1 : |Y-(N:ℝ)*f|≤C*(N:ℝ)^(1-δ) := by
    simpa only [Y,f,N,b.jointCountReal_as_nat] using h k u target i ⌈X⌉₊ N hn
  have h2 : |(N:ℝ)*f-L*f|≤1 := by
    rw [←sub_mul,abs_mul,abs_of_nonneg hf0']
    simpa only [one_mul] using mul_le_mul hN1 hf1' hf0' zero_le_one
  have hs : 0≤1-δ := by linarith
  have hs' : 1-δ≤1 := by linarith
  have hLr : 0≤L := by linarith
  have hp : (N:ℝ)^(1-δ)≤2*L^(1-δ) := by
    calc
      _ ≤ (2*L)^(1-δ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hN2 hs
      _ = (2:ℝ)^(1-δ)*L^(1-δ) := Real.mul_rpow (by norm_num) hLr
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hs').trans_eq (Real.rpow_one _))
        (Real.rpow_nonneg hLr _)
  have hp' : 1≤L^(1-δ) := Real.one_le_rpow (by linarith) hs
  change |Y-L*f|≤(2*C+1)*L^(1-δ)
  calc
    _ ≤ |Y-(N:ℝ)*f|+|(N:ℝ)*f-L*f| := abs_sub_le _ _ _
    _ ≤ C*(2*L^(1-δ))+1 := add_le_add (h1.trans (mul_le_mul_of_nonneg_left hp hC)) h2
    _ ≤ _ := by nlinarith only [hp']

#print axioms joint_count_rate_nat
#print axioms joint_count_rate_real
end RationalBase.Base

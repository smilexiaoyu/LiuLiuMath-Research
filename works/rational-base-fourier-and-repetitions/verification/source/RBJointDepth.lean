import RBQuantitative

namespace RationalBase

/-- Choose a logarithmic truncation depth small enough to retain the Fourier gain
and large enough to turn the probability of nonabsorption into a power gain. -/
theorem joint_choose_depth (p D : Nat) (hp : 1<p) (hD : 0<D) (η a : ℝ)
    (he : 0<η) (he' : η≤1/2) (ha : 0<a) (ha' : a<1) :
    ∃ δ : ℝ,0<δ ∧ δ≤η/2 ∧ ∀ L : Nat,0<L →
      ∃ n : Nat,p^(D*n)≤L ∧
        (p:ℝ)^(D*n)*(L:ℝ)^(1-η)≤(L:ℝ)^(1-δ) ∧
        a^n≤a⁻¹*(L:ℝ)^(-δ) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (2/η:ℝ)
  have hkη : 2≤(k:ℝ)*η := by
    exact (div_le_iff₀ he).mp hk
  have hk0 : 0<(k:ℝ) := by
    by_contra! hkneg
    nlinarith only [hkη,mul_nonpos_of_nonpos_of_nonneg hkneg he.le]
  have hkNat : 0<k := Nat.cast_pos.mp hk0
  let U := (k:ℝ)*(D:ℝ)*Real.log (p:ℝ)
  have hlogp : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp)
  have hU : 0<U := mul_pos (mul_pos hk0 (Nat.cast_pos.mpr hD)) hlogp
  have hloga : Real.log a<0 := Real.log_neg ha ha'
  let δ := min (η/2) (-Real.log a/U)
  have hd : 0<δ := lt_min (by linarith) (div_pos (neg_pos.mpr hloga) hU)
  have hdη : δ≤η/2 := min_le_left _ _
  have hdU : δ≤-Real.log a/U := min_le_right _ _
  refine ⟨δ,hd,hdη,fun L hL=>?_⟩
  let P := p^(k*D)
  let n := Nat.log P L
  have hP : 1<P := one_lt_pow₀ hp (Nat.ne_of_gt (Nat.mul_pos hkNat hD))
  have hn1 : P^n≤L := Nat.pow_log_le_self _ (Nat.ne_of_gt hL)
  have hn2 : L<P^(n+1) := Nat.lt_pow_succ_log_self hP _
  have hL1 : (1:ℝ)≤(L:ℝ) := by exact_mod_cast hL
  have hLpos : (0:ℝ)<(L:ℝ) := Nat.cast_pos.mpr hL
  have hlogL : 0≤Real.log (L:ℝ) := Real.log_nonneg hL1
  have pow1 : (p^(D*n))^k=P^n := by unfold P; rw [←pow_mul,←pow_mul]; congr 1; ring
  have hsub : p^(D*n)≤L := by
    have hn : p^(D*n)≤(p^(D*n))^k :=
      le_self_pow₀ (one_le_pow₀ (Nat.le_of_lt hp)) (Nat.ne_of_gt hkNat)
    exact hn.trans (pow1.trans_le hn1)
  have hUeq (j : Nat) : Real.log ((P:ℝ)^j)=(j:ℝ)*U := by
    unfold U P
    push_cast
    rw [Real.log_pow,Real.log_pow,Nat.cast_mul]
  have lower : (n:ℝ)*U≤Real.log (L:ℝ) := by
    rw [←hUeq]
    exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr (by omega : 0<P)) n) (by exact_mod_cast hn1)
  have upper : Real.log (L:ℝ)≤((n:ℝ)+1)*U := by
    rw [←Nat.cast_one,←Nat.cast_add,←hUeq]
    exact Real.log_le_log hLpos (by exact_mod_cast hn2.le)
  have hec : 1/(k:ℝ)≤η/2 := (div_le_iff₀ hk0).mpr (by nlinarith only [hkη])
  have hpLog : ((D*n:Nat):ℝ)*Real.log (p:ℝ)≤Real.log (L:ℝ)*(η/2) := by
    have eq : (k:ℝ)*(((D*n:Nat):ℝ)*Real.log (p:ℝ))=(n:ℝ)*U := by push_cast; unfold U; ring
    rw [←eq] at lower
    have hl : ((D*n:Nat):ℝ)*Real.log (p:ℝ)≤Real.log (L:ℝ)/(k:ℝ) := by
      apply (le_div_iff₀ hk0).mpr
      simpa only [mul_comm] using lower
    exact hl.trans (by rw [div_eq_mul_inv,←one_div]; exact mul_le_mul_of_nonneg_left hec hlogL)
  have hpBound : (p:ℝ)^(D*n)≤(L:ℝ)^(η/2) := by
    rw [←Real.exp_log (pow_pos (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hp)) (D*n)),
      Real.log_pow,Real.rpow_def_of_pos hLpos]
    exact Real.exp_le_exp.mpr hpLog
  refine ⟨n,hsub,?_,?_⟩
  · calc
      _ ≤ (L:ℝ)^(η/2)*(L:ℝ)^(1-η) :=
        mul_le_mul_of_nonneg_right hpBound (Real.rpow_nonneg hLpos.le _)
      _ = (L:ℝ)^(1-η/2) := by rw [←Real.rpow_add hLpos,show η/2+(1-η)=1-η/2 by ring]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hdη])
  · have htime : Real.log (L:ℝ)/U≤(n:ℝ)+1 := (div_le_iff₀ hU).mpr upper
    have hdec : (n:ℝ)*Real.log a≤-Real.log a + Real.log (L:ℝ)*(-δ) := by
      have h1 := mul_le_mul_of_nonpos_left htime hloga.le
      have h2 := mul_le_mul_of_nonneg_left hdU hlogL
      rw [div_eq_mul_inv] at h1 h2
      nlinarith only [h1,h2]
    rw [←Real.exp_log (pow_pos ha n),Real.log_pow,Real.rpow_def_of_pos hLpos,
      ←(Real.exp_neg (Real.log a)).trans (congrArg Inv.inv (Real.exp_log ha)),←Real.exp_add]
    exact Real.exp_le_exp.mpr hdec

#print axioms joint_choose_depth
end RationalBase

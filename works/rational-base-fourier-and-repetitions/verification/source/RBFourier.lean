import RBIntervalEnergy

open scoped BigOperators

namespace RationalBase.Base

/-- Uniform power saving for all rational-domain additive characters on
ordinary integer intervals. The constant and exponent coefficient depend
only on the base, and the norm-gap exponent is genuinely quantitative. -/
theorem interval_fourier_cancellation (b : Base) (hc : Nat.Coprime b.p b.q) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (ω : UnitPhase) (χ : ℚ →+ Additive UnitPhase)
      (X L : Nat), 0<L →
      ‖finiteIntervalSum (b.twistedInteger ω χ 0) X L‖ ≤
          C*(L:ℝ)^(1-c*phaseLength (ω^(b.p-b.q))^2) := by
  obtain ⟨D,hD,A,hA,gap⟩ := b.actual_twisted_block_gap hc
  let c0 := A/(1+4*A)/(4*(D:ℝ)*Real.log (b.p:ℝ))
  let c := min (1/8:ℝ) c0
  let E := Real.exp (1/2)
  have hp : 1<b.p := by have := b.qtwo; have := b.qltp; omega
  have hc0 : 0<c0 := by
    unfold c0
    apply div_pos (div_pos hA (by linarith))
    exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hD)) (Real.log_pos (by exact_mod_cast hp))
  have hc' : 0<c := lt_min (by norm_num) hc0
  have hE : 0<E := Real.exp_pos _
  refine ⟨c,3*E+2,hc',by positivity,fun ω χ X L hL => ?_⟩
  let m := Nat.log (b.p^(2*D)) L
  let P := b.p^(D*m)
  let t := phaseLength (ω^(b.p-b.q))^2
  let δ := c*t
  have ht0 : 0≤t := sq_nonneg _
  have ht4 : t≤4 := b.phase_gap_le_four ω
  have hδ0 : 0≤δ := mul_nonneg (le_of_lt hc') ht0
  have hδ : δ≤1/2 := by
    have hh : c≤1/8 := min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_right hh ht0
    have h2 := mul_le_mul_of_nonneg_left ht4 (show (0:ℝ)≤1/8 by norm_num)
    dsimp only [δ]
    linarith only [h1,h2]
  have hPc : 0<P := Nat.pow_pos b.p_pos
  have hLr : 0<(L:ℝ) := Nat.cast_pos.mpr hL
  have hL1 : 1≤(L:ℝ) := Nat.one_le_cast.mpr hL
  obtain ⟨hPL,hR⟩ := log_bookkeeping b.p D L hp hD hL
  obtain ⟨V,H,hH,upper⟩ := aligned_outer_bound (b.twistedInteger ω χ 0)
    (fun n => le_of_eq (b.norm_twistedInteger ω χ 0 n)) X L P hPc
  have hP : (P:ℝ)≤(L:ℝ)^(1/2:ℝ) := by
    have hh : ((L:ℝ)^(1/2:ℝ))^2=L := by
      rw [←Real.rpow_natCast ((L:ℝ)^(1/2:ℝ)) 2,←Real.rpow_mul (le_of_lt hLr)]
      norm_num
    exact (sq_le_sq₀ (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hLr) _)).mp (hPL.trans_eq hh.symm)
  have hP2 : (P:ℝ)≤(L:ℝ)^(1-δ) :=
    hP.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hδ]))
  have hP3 : (P:ℝ)≤(L:ℝ) :=
    hP.trans ((Real.rpow_le_rpow_of_exponent_le hL1 (show (1/2:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one _))
  have hH3 : ((H*P:Nat):ℝ)≤3*(L:ℝ) := by
    have h0 : ((H*P:Nat):ℝ)≤(L:ℝ)+2*(P:ℝ) := by exact_mod_cast hH
    linarith only [h0,hP3]
  have ene := b.aligned_interval_energy hc (le_of_lt hA) gap ω χ m V H
  let x := ‖finiteIntervalSum (b.twistedInteger ω χ 0) (P*V) (H*P)‖
  have hx := quantitative_from_blocks b.p D L m A t (H*P:Nat) x hp hD hL hA ht0 ht4
     (Nat.cast_nonneg _) (norm_nonneg _) hR ene
  have ex : (-(c0*t):ℝ)≤ -δ := by
    dsimp only [δ]
    linarith only [mul_le_mul_of_nonneg_right (show c≤c0 from min_le_right _ _) ht0]
  have hX : x≤(3*E)*(L:ℝ)^(1-δ) := by
    apply hx.trans
    have hcR := Real.rpow_le_rpow_of_exponent_le hL1 (show -c0*t≤-δ by simpa only [neg_mul] using ex)
    have h0 := mul_le_mul hH3 (mul_le_mul_of_nonneg_left hcR (le_of_lt hE))
      (mul_nonneg (le_of_lt hE) (Real.rpow_nonneg (le_of_lt hLr) _)) (by positivity : 0≤3*(L:ℝ))
    apply h0.trans_eq
    rw [show (1-δ:ℝ)=1+(-δ) by ring,Real.rpow_add hLr,Real.rpow_one]
    ring
  change ‖finiteIntervalSum (b.twistedInteger ω χ 0) X L‖≤(3*E+2)*(L:ℝ)^(1-δ)
  rw [add_mul]
  exact upper.trans (add_le_add hX (mul_le_mul_of_nonneg_left hP2 (by norm_num)))

#print axioms interval_fourier_cancellation
end RationalBase.Base

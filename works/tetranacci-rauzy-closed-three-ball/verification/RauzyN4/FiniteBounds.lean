import RauzyN4.Algebra

/-! Exact integer powers and rational bounds. Python proposes coefficients;
Lean checks every displayed bound against the defining real root. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000


theorem b_power1_lower : (20751602547/40000000000 : ℝ) ≤ b^1 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 518790063675/10^12) b_lower 1
  norm_num at h ⊢
  exact h

theorem b_power1_upper : b^1 ≤ (129697515919/250000000000 : ℝ) := by
  have h := pow_le_pow_left₀ (le_of_lt b_pos) b_upper 1
  norm_num at h ⊢
  exact h

theorem b_power2_lower : (430629008268656887209/1600000000000000000000 : ℝ) ≤ b^2 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 518790063675/10^12) b_lower 2
  norm_num at h ⊢
  exact h

theorem b_power2_upper : b^2 ≤ (16821445635559258414561/62500000000000000000000 : ℝ) := by
  have h := pow_le_pow_left₀ (le_of_lt b_pos) b_upper 2
  norm_num at h ⊢
  exact h

theorem b_power3_lower : (8936242024799944320875376121323/64000000000000000000000000000000 : ℝ) ≤ b^3 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 518790063675/10^12) b_lower 3
  norm_num at h ⊢
  exact h

theorem b_power3_upper : b^3 ≤ (2181699713098539990690359998896559/15625000000000000000000000000000000 : ℝ) := by
  have h := pow_le_pow_left₀ (le_of_lt b_pos) b_upper 3
  norm_num at h ⊢
  exact h

theorem b_power4_lower : (185441342762446961734535640388829347809681/2560000000000000000000000000000000000000000 : ℝ) ≤ b^4 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 518790063675/10^12) b_lower 4
  norm_num at h ⊢
  exact h

theorem b_power4_upper : b^4 ≤ (282961033270075623258221077756727283336822721/3906250000000000000000000000000000000000000000 : ℝ) := by
  have h := pow_le_pow_left₀ (le_of_lt b_pos) b_upper 4
  norm_num at h ⊢
  exact h

theorem M_iterate_0 (x : R4) : (M^[0]) x=![1*x 0+0*x 1+0*x 2+0*x 3,0*x 0+1*x 1+0*x 2+0*x 3,0*x 0+0*x 1+1*x 2+0*x 3,0*x 0+0*x 1+0*x 2+1*x 3] := by

  ext i
  fin_cases i <;> simp

theorem M_iterate_1 (x : R4) : (M^[1]) x=![1*x 0+1*x 1+1*x 2+1*x 3,1*x 0+0*x 1+0*x 2+0*x 3,0*x 0+1*x 1+0*x 2+0*x 3,0*x 0+0*x 1+1*x 2+0*x 3] := by

  rw [Function.iterate_succ_apply' (n := 0),M_iterate_0]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_2 (x : R4) : (M^[2]) x=![2*x 0+2*x 1+2*x 2+1*x 3,1*x 0+1*x 1+1*x 2+1*x 3,1*x 0+0*x 1+0*x 2+0*x 3,0*x 0+1*x 1+0*x 2+0*x 3] := by

  rw [Function.iterate_succ_apply' (n := 1),M_iterate_1]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_3 (x : R4) : (M^[3]) x=![4*x 0+4*x 1+3*x 2+2*x 3,2*x 0+2*x 1+2*x 2+1*x 3,1*x 0+1*x 1+1*x 2+1*x 3,1*x 0+0*x 1+0*x 2+0*x 3] := by

  rw [Function.iterate_succ_apply' (n := 2),M_iterate_2]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_4 (x : R4) : (M^[4]) x=![8*x 0+7*x 1+6*x 2+4*x 3,4*x 0+4*x 1+3*x 2+2*x 3,2*x 0+2*x 1+2*x 2+1*x 3,1*x 0+1*x 1+1*x 2+1*x 3] := by

  rw [Function.iterate_succ_apply' (n := 3),M_iterate_3]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_5 (x : R4) : (M^[5]) x=![15*x 0+14*x 1+12*x 2+8*x 3,8*x 0+7*x 1+6*x 2+4*x 3,4*x 0+4*x 1+3*x 2+2*x 3,2*x 0+2*x 1+2*x 2+1*x 3] := by

  rw [Function.iterate_succ_apply' (n := 4),M_iterate_4]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_6 (x : R4) : (M^[6]) x=![29*x 0+27*x 1+23*x 2+15*x 3,15*x 0+14*x 1+12*x 2+8*x 3,8*x 0+7*x 1+6*x 2+4*x 3,4*x 0+4*x 1+3*x 2+2*x 3] := by

  rw [Function.iterate_succ_apply' (n := 5),M_iterate_5]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_7 (x : R4) : (M^[7]) x=![56*x 0+52*x 1+44*x 2+29*x 3,29*x 0+27*x 1+23*x 2+15*x 3,15*x 0+14*x 1+12*x 2+8*x 3,8*x 0+7*x 1+6*x 2+4*x 3] := by

  rw [Function.iterate_succ_apply' (n := 6),M_iterate_6]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_8 (x : R4) : (M^[8]) x=![108*x 0+100*x 1+85*x 2+56*x 3,56*x 0+52*x 1+44*x 2+29*x 3,29*x 0+27*x 1+23*x 2+15*x 3,15*x 0+14*x 1+12*x 2+8*x 3] := by

  rw [Function.iterate_succ_apply' (n := 7),M_iterate_7]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_9 (x : R4) : (M^[9]) x=![208*x 0+193*x 1+164*x 2+108*x 3,108*x 0+100*x 1+85*x 2+56*x 3,56*x 0+52*x 1+44*x 2+29*x 3,29*x 0+27*x 1+23*x 2+15*x 3] := by

  rw [Function.iterate_succ_apply' (n := 8),M_iterate_8]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_10 (x : R4) : (M^[10]) x=![401*x 0+372*x 1+316*x 2+208*x 3,208*x 0+193*x 1+164*x 2+108*x 3,108*x 0+100*x 1+85*x 2+56*x 3,56*x 0+52*x 1+44*x 2+29*x 3] := by

  rw [Function.iterate_succ_apply' (n := 9),M_iterate_9]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_11 (x : R4) : (M^[11]) x=![773*x 0+717*x 1+609*x 2+401*x 3,401*x 0+372*x 1+316*x 2+208*x 3,208*x 0+193*x 1+164*x 2+108*x 3,108*x 0+100*x 1+85*x 2+56*x 3] := by

  rw [Function.iterate_succ_apply' (n := 10),M_iterate_10]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_12 (x : R4) : (M^[12]) x=![1490*x 0+1382*x 1+1174*x 2+773*x 3,773*x 0+717*x 1+609*x 2+401*x 3,401*x 0+372*x 1+316*x 2+208*x 3,208*x 0+193*x 1+164*x 2+108*x 3] := by

  rw [Function.iterate_succ_apply' (n := 11),M_iterate_11]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_13 (x : R4) : (M^[13]) x=![2872*x 0+2664*x 1+2263*x 2+1490*x 3,1490*x 0+1382*x 1+1174*x 2+773*x 3,773*x 0+717*x 1+609*x 2+401*x 3,401*x 0+372*x 1+316*x 2+208*x 3] := by

  rw [Function.iterate_succ_apply' (n := 12),M_iterate_12]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_14 (x : R4) : (M^[14]) x=![5536*x 0+5135*x 1+4362*x 2+2872*x 3,2872*x 0+2664*x 1+2263*x 2+1490*x 3,1490*x 0+1382*x 1+1174*x 2+773*x 3,773*x 0+717*x 1+609*x 2+401*x 3] := by

  rw [Function.iterate_succ_apply' (n := 13),M_iterate_13]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_15 (x : R4) : (M^[15]) x=![10671*x 0+9898*x 1+8408*x 2+5536*x 3,5536*x 0+5135*x 1+4362*x 2+2872*x 3,2872*x 0+2664*x 1+2263*x 2+1490*x 3,1490*x 0+1382*x 1+1174*x 2+773*x 3] := by

  rw [Function.iterate_succ_apply' (n := 14),M_iterate_14]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

theorem M_iterate_16 (x : R4) : (M^[16]) x=![20569*x 0+19079*x 1+16207*x 2+10671*x 3,10671*x 0+9898*x 1+8408*x 2+5536*x 3,5536*x 0+5135*x 1+4362*x 2+2872*x 3,2872*x 0+2664*x 1+2263*x 2+1490*x 3] := by

  rw [Function.iterate_succ_apply' (n := 15),M_iterate_15]
  ext i
  fin_cases i <;> simp [M,total] <;> ring

def contractionCoeff : Fin 4 → R4 := ![![20569-39648*b^1,19079-36776*b^1,16207-31240*b^1,10671-20569*b^1],![10671-39648*b^2,9898-36776*b^2,8408-31240*b^2,5536-20569*b^2],![5536-39648*b^3,5135-36776*b^3,4362-31240*b^3,2872-20569*b^3],![2872-39648*b^4,2664-36776*b^4,2263-31240*b^4,1490-20569*b^4]]

def contractionBound : Fin 4 → R4 := ![![(289/25000 : ℝ),(2339/100000 : ℝ),(159/100000 : ℝ),(719/100000 : ℝ)],![(659/50000 : ℝ),(97/12500 : ℝ),(3139/100000 : ℝ),(101/20000 : ℝ)],![(97/50000 : ℝ),(1193/100000 : ℝ),(157/50000 : ℝ),(2441/100000 : ℝ)],![(57/2500 : ℝ),(961/50000 : ℝ),(903/25000 : ℝ),(557/25000 : ℝ)]]

theorem contraction_coeff_bound (i j : Fin 4) : |contractionCoeff i j| ≤ contractionBound i j := by
  fin_cases i <;> fin_cases j <;> norm_num [contractionCoeff,contractionBound] <;>
    (try apply abs_le.mpr) <;> (try constructor) <;> linarith only [b_power1_lower,b_power1_upper,b_power2_lower,b_power2_upper,b_power3_lower,b_power3_upper,b_power4_lower,b_power4_upper]

theorem contraction_row_bound (i : Fin 4) : (∑ j : Fin 4,contractionBound i j) ≤ (1/9 : ℝ) := by
  fin_cases i <;> norm_num [contractionBound,Fin.sum_univ_succ]

theorem H_sixteen_formula {x : R4} (hx : x ∈ stablePlane) (i : Fin 4) :
    (H^[16]) x i=∑ j : Fin 4,contractionCoeff i j*x j := by
  have he : (H^[16]) x=P ((M^[16]) x) := by
    rw [← H_iterate_P,P_eq_self hx]
  rw [he,M_iterate_16]
  fin_cases i <;> simp [P,total,perron,contractionCoeff,Fin.sum_univ_succ] <;> ring

def counts : ℕ → Z4
  | 0 => ![1,0,0,0]
  | n+1 => ![counts n 0+counts n 1+counts n 2+counts n 3,counts n 0,counts n 1,counts n 2]

def countR (n : ℕ) : R4 := latticeVec (counts n)

theorem M_countR (n : ℕ) : M (countR n)=countR (n+1) := by
  ext i
  fin_cases i <;> simp [M,total,countR,latticeVec,counts]

theorem iterate_v_counts (n : ℕ) : (H^[n]) v=P (countR n) := by
  have hc : ∀ n, (M^[n]) e0=countR n := by
    intro n
    induction n with
    | zero => ext i; fin_cases i <;> simp [e0,countR,latticeVec,counts]
    | succ n ih => rw [Function.iterate_succ_apply',ih,M_countR]
  rw [v,H_iterate_P,hc]

theorem counts_eval_0 : counts 0=![1,0,0,0] := by

  rfl

theorem counts_eval_1 : counts 1=![1,1,0,0] := by

  change ![counts 0 0+counts 0 1+counts 0 2+counts 0 3,counts 0 0,counts 0 1,counts 0 2] = _
  rw [counts_eval_0]
  norm_num

theorem counts_eval_2 : counts 2=![2,1,1,0] := by

  change ![counts 1 0+counts 1 1+counts 1 2+counts 1 3,counts 1 0,counts 1 1,counts 1 2] = _
  rw [counts_eval_1]
  norm_num

theorem counts_eval_3 : counts 3=![4,2,1,1] := by

  change ![counts 2 0+counts 2 1+counts 2 2+counts 2 3,counts 2 0,counts 2 1,counts 2 2] = _
  rw [counts_eval_2]
  norm_num

theorem counts_eval_4 : counts 4=![8,4,2,1] := by

  change ![counts 3 0+counts 3 1+counts 3 2+counts 3 3,counts 3 0,counts 3 1,counts 3 2] = _
  rw [counts_eval_3]
  norm_num

theorem counts_eval_5 : counts 5=![15,8,4,2] := by

  change ![counts 4 0+counts 4 1+counts 4 2+counts 4 3,counts 4 0,counts 4 1,counts 4 2] = _
  rw [counts_eval_4]
  norm_num

theorem counts_eval_6 : counts 6=![29,15,8,4] := by

  change ![counts 5 0+counts 5 1+counts 5 2+counts 5 3,counts 5 0,counts 5 1,counts 5 2] = _
  rw [counts_eval_5]
  norm_num

theorem counts_eval_7 : counts 7=![56,29,15,8] := by

  change ![counts 6 0+counts 6 1+counts 6 2+counts 6 3,counts 6 0,counts 6 1,counts 6 2] = _
  rw [counts_eval_6]
  norm_num

theorem counts_eval_8 : counts 8=![108,56,29,15] := by

  change ![counts 7 0+counts 7 1+counts 7 2+counts 7 3,counts 7 0,counts 7 1,counts 7 2] = _
  rw [counts_eval_7]
  norm_num

theorem counts_eval_9 : counts 9=![208,108,56,29] := by

  change ![counts 8 0+counts 8 1+counts 8 2+counts 8 3,counts 8 0,counts 8 1,counts 8 2] = _
  rw [counts_eval_8]
  norm_num

theorem counts_eval_10 : counts 10=![401,208,108,56] := by

  change ![counts 9 0+counts 9 1+counts 9 2+counts 9 3,counts 9 0,counts 9 1,counts 9 2] = _
  rw [counts_eval_9]
  norm_num

theorem counts_eval_11 : counts 11=![773,401,208,108] := by

  change ![counts 10 0+counts 10 1+counts 10 2+counts 10 3,counts 10 0,counts 10 1,counts 10 2] = _
  rw [counts_eval_10]
  norm_num

theorem counts_eval_12 : counts 12=![1490,773,401,208] := by

  change ![counts 11 0+counts 11 1+counts 11 2+counts 11 3,counts 11 0,counts 11 1,counts 11 2] = _
  rw [counts_eval_11]
  norm_num

theorem counts_eval_13 : counts 13=![2872,1490,773,401] := by

  change ![counts 12 0+counts 12 1+counts 12 2+counts 12 3,counts 12 0,counts 12 1,counts 12 2] = _
  rw [counts_eval_12]
  norm_num

theorem counts_eval_14 : counts 14=![5536,2872,1490,773] := by

  change ![counts 13 0+counts 13 1+counts 13 2+counts 13 3,counts 13 0,counts 13 1,counts 13 2] = _
  rw [counts_eval_13]
  norm_num

theorem counts_eval_15 : counts 15=![10671,5536,2872,1490] := by

  change ![counts 14 0+counts 14 1+counts 14 2+counts 14 3,counts 14 0,counts 14 1,counts 14 2] = _
  rw [counts_eval_14]
  norm_num

theorem counts_eval_16 : counts 16=![20569,10671,5536,2872] := by

  change ![counts 15 0+counts 15 1+counts 15 2+counts 15 3,counts 15 0,counts 15 1,counts 15 2] = _
  rw [counts_eval_15]
  norm_num

theorem counts_eval_17 : counts 17=![39648,20569,10671,5536] := by

  change ![counts 16 0+counts 16 1+counts 16 2+counts 16 3,counts 16 0,counts 16 1,counts 16 2] = _
  rw [counts_eval_16]
  norm_num

theorem counts_eval_18 : counts 18=![76424,39648,20569,10671] := by

  change ![counts 17 0+counts 17 1+counts 17 2+counts 17 3,counts 17 0,counts 17 1,counts 17 2] = _
  rw [counts_eval_17]
  norm_num

theorem counts_eval_19 : counts 19=![147312,76424,39648,20569] := by

  change ![counts 18 0+counts 18 1+counts 18 2+counts 18 3,counts 18 0,counts 18 1,counts 18 2] = _
  rw [counts_eval_18]
  norm_num

theorem counts_eval_20 : counts 20=![283953,147312,76424,39648] := by

  change ![counts 19 0+counts 19 1+counts 19 2+counts 19 3,counts 19 0,counts 19 1,counts 19 2] = _
  rw [counts_eval_19]
  norm_num

theorem counts_eval_21 : counts 21=![547337,283953,147312,76424] := by

  change ![counts 20 0+counts 20 1+counts 20 2+counts 20 3,counts 20 0,counts 20 1,counts 20 2] = _
  rw [counts_eval_20]
  norm_num

theorem counts_eval_22 : counts 22=![1055026,547337,283953,147312] := by

  change ![counts 21 0+counts 21 1+counts 21 2+counts 21 3,counts 21 0,counts 21 1,counts 21 2] = _
  rw [counts_eval_21]
  norm_num

theorem counts_eval_23 : counts 23=![2033628,1055026,547337,283953] := by

  change ![counts 22 0+counts 22 1+counts 22 2+counts 22 3,counts 22 0,counts 22 1,counts 22 2] = _
  rw [counts_eval_22]
  norm_num

theorem counts_eval_24 : counts 24=![3919944,2033628,1055026,547337] := by

  change ![counts 23 0+counts 23 1+counts 23 2+counts 23 3,counts 23 0,counts 23 1,counts 23 2] = _
  rw [counts_eval_23]
  norm_num

theorem counts_eval_25 : counts 25=![7555935,3919944,2033628,1055026] := by

  change ![counts 24 0+counts 24 1+counts 24 2+counts 24 3,counts 24 0,counts 24 1,counts 24 2] = _
  rw [counts_eval_24]
  norm_num

theorem counts_eval_26 : counts 26=![14564533,7555935,3919944,2033628] := by

  change ![counts 25 0+counts 25 1+counts 25 2+counts 25 3,counts 25 0,counts 25 1,counts 25 2] = _
  rw [counts_eval_25]
  norm_num

theorem counts_eval_27 : counts 27=![28074040,14564533,7555935,3919944] := by

  change ![counts 26 0+counts 26 1+counts 26 2+counts 26 3,counts 26 0,counts 26 1,counts 26 2] = _
  rw [counts_eval_26]
  norm_num

theorem counts_eval_28 : counts 28=![54114452,28074040,14564533,7555935] := by

  change ![counts 27 0+counts 27 1+counts 27 2+counts 27 3,counts 27 0,counts 27 1,counts 27 2] = _
  rw [counts_eval_27]
  norm_num

theorem counts_eval_29 : counts 29=![104308960,54114452,28074040,14564533] := by

  change ![counts 28 0+counts 28 1+counts 28 2+counts 28 3,counts 28 0,counts 28 1,counts 28 2] = _
  rw [counts_eval_28]
  norm_num

theorem counts_eval_30 : counts 30=![201061985,104308960,54114452,28074040] := by

  change ![counts 29 0+counts 29 1+counts 29 2+counts 29 3,counts 29 0,counts 29 1,counts 29 2] = _
  rw [counts_eval_29]
  norm_num

theorem counts_eval_31 : counts 31=![387559437,201061985,104308960,54114452] := by

  change ![counts 30 0+counts 30 1+counts 30 2+counts 30 3,counts 30 0,counts 30 1,counts 30 2] = _
  rw [counts_eval_30]
  norm_num

def initialBound : Fin 32 → R4 := ![![(48121/100000 : ℝ),(5383/20000 : ℝ),(13963/100000 : ℝ),(1811/25000 : ℝ)],![(3759/100000 : ℝ),(11543/25000 : ℝ),(13963/50000 : ℝ),(1811/12500 : ℝ)],![(7517/100000 : ℝ),(3829/50000 : ℝ),(44149/100000 : ℝ),(1811/6250 : ℝ)],![(15033/100000 : ℝ),(3063/20000 : ℝ),(1463/12500 : ℝ),(841/2000 : ℝ)],![(4363/20000 : ℝ),(743/20000 : ℝ),(2361/25000 : ℝ),(4329/50000 : ℝ)],![(1123/25000 : ℝ),(3897/20000 : ℝ),(1231/25000 : ℝ),(10071/100000 : ℝ)],![(209/4000 : ℝ),(3601/50000 : ℝ),(18079/100000 : ℝ),(5653/100000 : ℝ)],![(2933/100000 : ℝ),(3373/50000 : ℝ),(7991/100000 : ℝ),(1767/10000 : ℝ)],![(9167/100000 : ℝ),(1823/100000 : ℝ),(4279/100000 : ℝ),(6711/100000 : ℝ)],![(1741/50000 : ℝ),(7361/100000 : ℝ),(443/50000 : ℝ),(953/20000 : ℝ)],![(309/12500 : ℝ),(1191/25000 : ℝ),(837/12500 : ℝ),(541/100000 : ℝ)],![(281/100000 : ℝ),(2327/100000 : ℝ),(4689/100000 : ℝ),(1347/20000 : ℝ)],![(1747/50000 : ℝ),(1047/50000 : ℝ),(1387/100000 : ℝ),(4201/100000 : ℝ)],![(109/5000 : ℝ),(591/25000 : ℝ),(1507/100000 : ℝ),(1691/100000 : ℝ)],![(877/100000 : ℝ),(527/20000 : ℝ),(133/6250 : ℝ),(277/20000 : ℝ)],![(719/100000 : ℝ),(101/20000 : ℝ),(2441/100000 : ℝ),(557/25000 : ℝ)],![(289/25000 : ℝ),(659/50000 : ℝ),(97/50000 : ℝ),(57/2500 : ℝ)],![(1183/100000 : ℝ),(543/100000 : ℝ),(1/100 : ℝ),(359/100000 : ℝ)],![(187/100000 : ℝ),(8/625 : ℝ),(123/25000 : ℝ),(487/50000 : ℝ)],![(101/20000 : ℝ),(19/25000 : ℝ),(143/12500 : ℝ),(563/100000 : ℝ)],![(73/25000 : ℝ),(657/100000 : ℝ),(31/20000 : ℝ),(1103/100000 : ℝ)],![(143/25000 : ℝ),(1/20000 : ℝ),(503/100000 : ℝ),(3/4000 : ℝ)],![(39/100000 : ℝ),(69/12500 : ℝ),(3/50000 : ℝ),(127/25000 : ℝ)],![(33/12500 : ℝ),(11/6250 : ℝ),(241/50000 : ℝ),(43/100000 : ℝ)],![(23/100000 : ℝ),(69/25000 : ℝ),(91/50000 : ℝ),(239/50000 : ℝ)],![(249/100000 : ℝ),(107/100000 : ℝ),(21/10000 : ℝ),(37/25000 : ℝ)],![(79/100000 : ℝ),(209/100000 : ℝ),(87/100000 : ℝ),(221/100000 : ℝ)],![(119/100000 : ℝ),(7/5000 : ℝ),(179/100000 : ℝ),(71/100000 : ℝ)],![(19/50000 : ℝ),(21/20000 : ℝ),(133/100000 : ℝ),(23/12500 : ℝ)],![(49/50000 : ℝ),(89/100000 : ℝ),(21/25000 : ℝ),(61/50000 : ℝ)],![(93/100000 : ℝ),(7/10000 : ℝ),(37/50000 : ℝ),(97/100000 : ℝ)],![(107/100000 : ℝ),(37/25000 : ℝ),(31/50000 : ℝ),(7/10000 : ℝ)]]

theorem initial_coeff_bound (k : Fin 32) (i : Fin 4) : |(H^[k.val]) v i| ≤ initialBound k i := by
  rw [iterate_v_counts]
  fin_cases k <;> fin_cases i <;>
    norm_num [abs_le,abs_of_pos b_pos,P,countR,latticeVec,total,perron,initialBound,counts_eval_0,counts_eval_1,counts_eval_2,counts_eval_3,counts_eval_4,counts_eval_5,counts_eval_6,counts_eval_7,counts_eval_8,counts_eval_9,counts_eval_10,counts_eval_11,counts_eval_12,counts_eval_13,counts_eval_14,counts_eval_15,counts_eval_16,counts_eval_17,counts_eval_18,counts_eval_19,counts_eval_20,counts_eval_21,counts_eval_22,counts_eval_23,counts_eval_24,counts_eval_25,counts_eval_26,counts_eval_27,counts_eval_28,counts_eval_29,counts_eval_30,counts_eval_31] <;>
    (try apply abs_le.mpr) <;> (try constructor) <;> linarith only [b_power1_lower,b_power1_upper,b_power2_lower,b_power2_upper,b_power3_lower,b_power3_upper,b_power4_lower,b_power4_upper]

theorem initial_bound_le_one (k : Fin 32) (i : Fin 4) : initialBound k i ≤ 1 := by
  fin_cases k <;> fin_cases i <;> norm_num [initialBound]

theorem initial_sum_bound (i : Fin 4) : (∑ k : Fin 32,initialBound k i) ≤ (7/4 : ℝ) := by
  fin_cases i <;> norm_num [initialBound,Fin.sum_univ_succ]

end RauzyN4

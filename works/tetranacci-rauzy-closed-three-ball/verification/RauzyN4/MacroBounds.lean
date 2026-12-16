import RauzyN4.PrincipalArcEquation

noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000

def macroPower : Fin 2 → ℕ := ![4,5]

def macroCoeff : Fin 2 → Fin 4 → R4 := ![![![8-15*b^1,7-14*b^1,6-12*b^1,4-8*b^1],![4-15*b^2,4-14*b^2,3-12*b^2,2-8*b^2],![2-15*b^3,2-14*b^3,2-12*b^3,1-8*b^3],![1-15*b^4,1-14*b^4,1-12*b^4,1-8*b^4]],![![15-29*b^1,14-27*b^1,12-23*b^1,8-15*b^1],![8-29*b^2,7-27*b^2,6-23*b^2,4-15*b^2],![4-29*b^3,4-27*b^3,3-23*b^3,2-15*b^3],![2-29*b^4,2-27*b^4,2-23*b^4,1-15*b^4]]]

def macroBound : Fin 2 → Fin 4 → R4 := ![![![(4363/20000 : ℝ),(26307/100000 : ℝ),(22549/100000 : ℝ),(15033/100000 : ℝ)],![(743/20000 : ℝ),(29/125 : ℝ),(5743/25000 : ℝ),(3063/20000 : ℝ)],![(2361/25000 : ℝ),(113/2500 : ℝ),(16223/50000 : ℝ),(1463/12500 : ℝ)],![(4329/50000 : ℝ),(707/50000 : ℝ),(523/4000 : ℝ),(841/2000 : ℝ)]],![![(1123/25000 : ℝ),(367/50000 : ℝ),(6783/100000 : ℝ),(4363/20000 : ℝ)],![(3897/20000 : ℝ),(26687/100000 : ℝ),(1903/10000 : ℝ),(743/20000 : ℝ)],![(1231/25000 : ℝ),(23003/100000 : ℝ),(21147/100000 : ℝ),(2361/25000 : ℝ)],![(10071/100000 : ℝ),(2209/50000 : ℝ),(33393/100000 : ℝ),(4329/50000 : ℝ)]]]

theorem macro_coeff_bound (k : Fin 2) (i j : Fin 4) : |macroCoeff k i j| ≤ macroBound k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [macroCoeff,macroBound,abs_le] <;>
    (try constructor) <;> linarith only [b_power1_lower,b_power1_upper,b_power2_lower,b_power2_upper,b_power3_lower,b_power3_upper,b_power4_lower,b_power4_upper]

theorem macro_row_bound (k : Fin 2) (i : Fin 4) : (∑ j : Fin 4,macroBound k i j) ≤ (9/10 : ℝ) := by
  fin_cases k <;> fin_cases i <;> norm_num [macroBound,Fin.sum_univ_succ]

theorem macro_power_formula (k : Fin 2) (x : R4) (i : Fin 4) :
    P ((M^[macroPower k]) x) i=∑ j : Fin 4,macroCoeff k i j*x j := by
  fin_cases k <;> fin_cases i <;> simp [macroPower,M_iterate_4,M_iterate_5,P,total,perron,macroCoeff,Fin.sum_univ_succ] <;> ring

end RauzyN4

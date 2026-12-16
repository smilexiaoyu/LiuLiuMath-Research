import RauzyN4.FiniteBounds

/-! A rational block contraction in ORIGINAL coordinates. No external Pisot
or eigenvalue theorem is assumed. This controls all infinite tails. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 2000000

def Hn : ℕ → R4 →L[ℝ] R4
  | 0 => ContinuousLinearMap.id ℝ R4
  | n+1 => Hcontinuous.comp (Hn n)

@[simp] theorem Hn_apply (n : ℕ) (x : R4) : Hn n x=(H^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change H (Hn n x)=H ((H^[n]) x)
    rw [ih]

theorem iterate_mem_plane {x : R4} (hx : x ∈ stablePlane) (n : ℕ) :
    (H^[n]) x ∈ stablePlane := by
  cases n with
  | zero => exact hx
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact H_mem_plane ((H^[n]) x)

theorem v_mem_plane : v ∈ stablePlane := total_P e0

theorem H_sixteen_norm {x : R4} (hx : x ∈ stablePlane) :
    ‖(H^[16]) x‖ ≤ (1/9 : ℝ)*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
  intro i
  rw [Real.norm_eq_abs,H_sixteen_formula hx]
  calc
    |∑ j : Fin 4,contractionCoeff i j*x j| ≤ ∑ j : Fin 4,|contractionCoeff i j*x j| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => contractionCoeff i j*x j)
    _ ≤ ∑ j : Fin 4,contractionBound i j*‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul (contraction_coeff_bound i j)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j)
        (abs_nonneg _) (le_trans (abs_nonneg _) (contraction_coeff_bound i j))
    _ = (∑ j : Fin 4,contractionBound i j)*‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (1/9 : ℝ)*‖x‖ := mul_le_mul_of_nonneg_right (contraction_row_bound i) (norm_nonneg _)

theorem H_thirtytwo_norm {x : R4} (hx : x ∈ stablePlane) :
    ‖(H^[32]) x‖ ≤ (1/81 : ℝ)*‖x‖ := by
  rw [show (32 : ℕ)=16+16 by decide,Function.iterate_add_apply]
  calc
    _ ≤ (1/9 : ℝ)*‖(H^[16]) x‖ := H_sixteen_norm (iterate_mem_plane hx 16)
    _ ≤ (1/9 : ℝ)*((1/9 : ℝ)*‖x‖) := mul_le_mul_of_nonneg_left (H_sixteen_norm hx) (by norm_num)
    _ = _ := by ring

theorem initial_iterate_norm (n : ℕ) (hn : n<32) : ‖(H^[n]) v‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (initial_coeff_bound ⟨n,hn⟩ i).trans (initial_bound_le_one ⟨n,hn⟩ i)

theorem iterate_v_geometric (n : ℕ) : ‖(H^[n]) v‖ ≤ 5*(9/10 : ℝ)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n<16
    · have h1 := initial_iterate_norm n (by omega)
      have h2 : (1 : ℝ) ≤ 5*(9/10 : ℝ)^n := by interval_cases n <;> norm_num
      exact h1.trans h2
    · let m := n-16
      have hm : m<n := by dsimp [m]; omega
      have he : n=16+m := by dsimp [m]; omega
      have hi := ih m hm
      rw [he,Function.iterate_add_apply]
      calc
        _ ≤ (1/9 : ℝ)*‖(H^[m]) v‖ := H_sixteen_norm (iterate_mem_plane v_mem_plane m)
        _ ≤ (1/9 : ℝ)*(5*(9/10 : ℝ)^m) := mul_le_mul_of_nonneg_left hi (by norm_num)
        _ ≤ 5*(9/10 : ℝ)^(16+m) := by
          rw [pow_add]
          have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 9/10) m
          norm_num
          nlinarith

theorem summable_majorant : Summable (fun n : ℕ => 5*(9/10 : ℝ)^n) :=
  (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9/10) (by norm_num)).mul_left 5

theorem stable_difference {x y : R4} (hx : x ∈ stablePlane) (hy : y ∈ stablePlane) :
    x-y ∈ stablePlane := by
  change total (x-y)=0
  have he : total (x-y)=total x-total y := by simp [total]; ring
  rw [he,hx,hy]; ring

theorem iterate_sub (n : ℕ) (x y : R4) : (H^[n]) (x-y)=(H^[n]) x-(H^[n]) y := by
  simpa only [Hn_apply] using (Hn n).map_sub x y

theorem iterate_add (n : ℕ) (x y : R4) : (H^[n]) (x+y)=(H^[n]) x+(H^[n]) y := by
  simpa only [Hn_apply] using (Hn n).map_add x y

theorem iterate_smul (n : ℕ) (r : ℝ) (x : R4) : (H^[n]) (r • x)=r • (H^[n]) x := by
  simpa only [Hn_apply] using (Hn n).map_smul r x

theorem H_fixed_sixteen_zero {x : R4} (hx : x ∈ stablePlane) (he : (H^[16]) x=x) : x=0 := by
  have hb := H_sixteen_norm hx
  rw [he] at hb
  apply norm_eq_zero.mp
  have hn := norm_nonneg x
  linarith

end RauzyN4

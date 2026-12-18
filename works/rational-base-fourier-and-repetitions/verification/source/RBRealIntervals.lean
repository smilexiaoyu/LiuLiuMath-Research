import RBRealFourier
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators

namespace RationalBase

/-- Half-open real intervals contain exactly the indicated finite set of
ordinary nonnegative integers. -/
theorem real_interval_membership (X L : ℝ) (n : Nat) :
    n∈Finset.Ico ⌈X⌉₊ ⌈X+L⌉₊ ↔ X≤(n:ℝ) ∧ (n:ℝ)<X+L := by
  rw [Finset.mem_Ico,Nat.ceil_le,Nat.lt_ceil]

theorem Base.rational_base_fourier_real_intervals (b : Base) (hc : Nat.Coprime b.p b.q) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (u : ℂ), ‖u‖=1 → ∀ (θ X L : ℝ), 0≤X → 2≤L →
      ‖∑ n ∈ Finset.Ico ⌈X⌉₊ ⌈X+L⌉₊,u^(b.digitSum n)*
          Complex.exp ((θ:ℂ)*(n:ℂ)*Complex.I)‖
        ≤ C*L^(1-c*‖1-u^(b.p-b.q)‖^2) := by
  obtain ⟨c₀,C,hc0,hC,h⟩ := b.rational_base_real_fourier hc
  let c := min (1/8:ℝ) c₀
  refine ⟨c,2*C,lt_min (by norm_num) hc0,(by positivity),fun u hu θ X L hX hL => ?_⟩
  let n₀ := ⌈X⌉₊
  let n₁ := ⌈X+L⌉₊
  let N := n₁-n₀
  have hX1 : 0≤X+L := by linarith
  have hk1 : X+L≤(n₁:ℝ) := Nat.le_ceil _
  have hk0 : (n₀:ℝ)<X+1 := Nat.ceil_lt_add_one hX
  have hNs : n₀<n₁ := by exact_mod_cast (show (n₀:ℝ)<n₁ by linarith)
  have hN : 0<N := Nat.sub_pos_of_lt hNs
  have hN2 : (N:ℝ)≤2*L := by
    have hu1 : (n₁:ℝ)<X+L+1 := Nat.ceil_lt_add_one hX1
    have hu0 : X≤(n₀:ℝ) := Nat.le_ceil _
    unfold N
    rw [Nat.cast_sub (Nat.le_of_lt hNs)]
    linarith
  let t := ‖1-u^(b.p-b.q)‖^2
  have ht : 0≤t := sq_nonneg _
  have ht4 : t≤4 := by
    change ‖1-u^(b.p-b.q)‖^2≤4
    rw [←value_asUnitPhase_pow u hu]
    exact b.phase_gap_le_four (asUnitPhase u hu)
  let s := 1-c*t
  have hs : 0≤s := by
    have hh := mul_le_mul_of_nonneg_right (show c≤(1/8:ℝ) from min_le_left _ _) ht
    have hg := mul_le_mul_of_nonneg_left ht4 (show (0:ℝ)≤1/8 by norm_num)
    dsimp only [s]
    linarith only [hh,hg]
  have hs1 : s≤1 := sub_le_self _ (mul_nonneg (le_of_lt (lt_min (by norm_num) hc0)) ht)
  have hs0 : 1-c₀*t≤s := by
    dsimp only [s]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (show c≤c₀ from min_le_right _ _) ht) _
  have hmain := h u hu θ n₀ N hN
  change ‖∑ n ∈ Finset.Ico n₀ n₁,u^(b.digitSum n)*
        Complex.exp ((θ:ℂ)*(n:ℂ)*Complex.I)‖≤2*C*L^s
  rw [Finset.sum_Ico_eq_sum_range]
  calc
    _ ≤ C*(N:ℝ)^(1-c₀*t) := by simpa only [Nat.add_comm] using hmain
    _ ≤ C*(N:ℝ)^s := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) hs0) (le_of_lt hC)
    _ ≤ C*(2*L)^s := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hN2 hs) (le_of_lt hC)
    _ = C*((2:ℝ)^s*L^s) := by rw [Real.mul_rpow (by norm_num) (by linarith)]
    _ ≤ _ := by
      have hh : (2:ℝ)^s≤2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1).trans_eq (Real.rpow_one _)
      calc
        _ ≤ C*(2*L^s) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (by linarith) _)) (le_of_lt hC)
        _ = _ := by ring

#print axioms Base.rational_base_fourier_real_intervals
end RationalBase

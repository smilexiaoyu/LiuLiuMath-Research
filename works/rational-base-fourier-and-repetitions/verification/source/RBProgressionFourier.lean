import RBExpFilter
import RBRealFourier

open scoped BigOperators
namespace RationalBase.Base

/-- The actual progression indicator is a normalized character average.
Uniformity in θ ensures no extra factor H in this analytic bound. -/
theorem nonresonant_progression_fourier (b : Base) (hc : Nat.Coprime b.p b.q) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (u : ℂ), ‖u‖=1 → ∀ (H A X L : Nat),
      0<H → 0<L →
      ‖∑ i ∈ (Finset.range L).filter (fun i => (X+i)%H=A%H),u^(b.digitSum (X+i))‖
        ≤ C*(L:ℝ)^(1-c*‖1-u^(b.p-b.q)‖^2) := by
  obtain ⟨c,C,hc0,hC,h⟩ := b.rational_base_real_fourier hc
  refine ⟨c,C,hc0,hC,fun u hu H A X L hH hL => ?_⟩
  classical
  let z (j : Nat) := (primitiveFrequencyRoot H)^(-(A:Int)*(j:Int))
  let θ (j : Nat) := 2*Real.pi*(j:ℝ)/(H:ℝ)
  let S (j : Nat) := ∑ i ∈ Finset.range L,u^(b.digitSum (X+i))*
    Complex.exp ((θ j:ℂ)*((X+i:Nat):ℂ)*Complex.I)
  let M := C*(L:ℝ)^(1-c*‖1-u^(b.p-b.q)‖^2)
  have r (n : Nat) : (if n%H=A%H then (1:ℂ) else 0)=
      (H:ℂ)⁻¹*∑ j ∈ Finset.range H,z j*Complex.exp ((θ j:ℂ)*(n:ℂ)*Complex.I) :=
    residue_filter_as_exponential hH A n
  have eq : (∑ i ∈ (Finset.range L).filter (fun i => (X+i)%H=A%H),u^(b.digitSum (X+i))) =
      (H:ℂ)⁻¹*∑ j ∈ Finset.range H,z j*S j := by
    rw [Finset.sum_filter]
    calc
      _ = ∑ i ∈ Finset.range L,(if (X+i)%H=A%H then (1:ℂ) else 0)*u^(b.digitSum (X+i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        split_ifs <;> simp
      _ = _ := by
        simp_rw [r,mul_assoc,Finset.sum_mul]
        rw [←Finset.mul_sum,Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        unfold S
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
  rw [eq,norm_mul,norm_inv,Complex.norm_natCast]
  have hs (j : Nat) : ‖z j*S j‖≤M := by
    have hz : ‖z j‖=1 := root_coeff_norm_one H _
    rw [norm_mul,hz,one_mul]
    exact h u hu (θ j) X L hL
  have hi : ((H:ℝ)⁻¹)*(H:ℝ)=1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hH))
  calc
    _ ≤ ((H:ℝ)⁻¹)*∑ j ∈ Finset.range H,‖z j*S j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ((H:ℝ)⁻¹)*∑ _ ∈ Finset.range H,M :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hs j)) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,hi,one_mul]

#print axioms nonresonant_progression_fourier
end RationalBase.Base

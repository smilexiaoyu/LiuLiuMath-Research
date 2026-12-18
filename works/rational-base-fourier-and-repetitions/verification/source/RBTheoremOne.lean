import RBRealIntervals
import RBResonance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open scoped BigOperators
namespace RationalBase.Base

/-- Paper Theorem 1.1, with the bound stated pointwise and uniformly in
theta (equivalent to the supremum bound), together with its exact
resonant case. Ordinary integers in the half-open real interval are
represented by Ico of the two natural ceilings. -/
theorem rationalBaseFourier_theorem_1_1 (b : Base) (hc : Nat.Coprime b.p b.q) :
    (∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (u : ℂ), ‖u‖=1 →
       ∀ (θ X L : ℝ), 0≤X → 2≤L →
        ‖∑ n ∈ Finset.Ico ⌈X⌉₊ ⌈X+L⌉₊,u^(b.digitSum n)*
           Complex.exp (((2*Real.pi*θ:ℝ):ℂ)*(n:ℂ)*Complex.I)‖
         ≤ C*L^(1-c*‖1-u^(b.p-b.q)‖^2)) ∧
    (∀ (u : ℂ), ‖u‖=1 → u^(b.p-b.q)=1 →
      (∀ n : Nat,u^(b.digitSum n)=u^(b.q*n)) ∧
      (∃ θ : ℝ,∀ n : Nat,u^(b.digitSum n)*
        Complex.exp (((2*Real.pi*θ:ℝ):ℂ)*(n:ℂ)*Complex.I)=1)) := by
  constructor
  · obtain ⟨c,C,hc0,hC,h⟩ := b.rational_base_fourier_real_intervals hc
    exact ⟨c,C,hc0,hC,fun u hu θ => h u hu (2*Real.pi*θ)⟩
  · intro u hu hr
    refine ⟨b.resonant_unfold u hr,?_⟩
    obtain ⟨t,ht⟩ := b.resonance_aligns_all_terms u hu hr
    refine ⟨t/(2*Real.pi),fun n => ?_⟩
    have h : (2*Real.pi)≠0 := mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)
    have he : (2*Real.pi)*(t/(2*Real.pi))=t := by field_simp
    rw [he]
    exact ht n

#print axioms rationalBaseFourier_theorem_1_1
end RationalBase.Base

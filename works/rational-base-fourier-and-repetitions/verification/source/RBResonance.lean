import RBDigitKernel
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace RationalBase.Base

/-- Resonant digit phases are exactly the corresponding ordinary
integer additive phases, not just asymptotically so. -/
theorem resonant_unfold (b : Base) {G : Type*} [Monoid G] (z : G)
    (hz : z^(b.p-b.q)=1) (n : Nat) :
    z^(b.digitSum n)=z^(b.q*n) := by
  let w := b.orbitMass n
  have hp : b.q+(b.p-b.q)=b.p := by have := b.qltp; omega
  have hm : b.p*w=b.q*w+(b.p-b.q)*w := by rw [←Nat.add_mul,hp]
  have h0 : b.digitSum n+b.p*w=b.q*n+b.q*w := b.digitSum_total n
  have he : b.digitSum n+(b.p-b.q)*w=b.q*n := by omega
  have ef := congrArg (fun j : Nat => z^j) he
  simpa only [pow_add,pow_mul,hz,one_pow,mul_one] using ef

theorem resonance_aligns_all_terms (b : Base) (u : ℂ) (hu : ‖u‖=1)
    (hr : u^(b.p-b.q)=1) :
    ∃ θ : ℝ, ∀ n : Nat,
      u^(b.digitSum n)*Complex.exp (((θ:ℂ)*(n:ℂ))*Complex.I)=1 := by
  refine ⟨-(b.q:ℝ)*Complex.arg u,fun n => ?_⟩
  have hu' : Complex.exp (((Complex.arg u:ℝ):ℂ)*Complex.I)=u := by
    have hh := Complex.norm_mul_exp_arg_mul_I u
    rw [hu,Complex.ofReal_one,one_mul] at hh
    exact hh
  have hx : (((( -(b.q:ℝ)*Complex.arg u:ℝ):ℂ)*(n:ℂ))*Complex.I) =
      -(((b.q*n:Nat):ℂ)*(((Complex.arg u:ℝ):ℂ)*Complex.I)) := by
    push_cast
    ring
  rw [b.resonant_unfold u hr n,hx,Complex.exp_neg,Complex.exp_nat_mul,hu']
  exact mul_inv_cancel₀ (pow_ne_zero _ (by intro hz; rw [hz,norm_zero] at hu; norm_num at hu))

#print axioms resonance_aligns_all_terms
end RationalBase.Base

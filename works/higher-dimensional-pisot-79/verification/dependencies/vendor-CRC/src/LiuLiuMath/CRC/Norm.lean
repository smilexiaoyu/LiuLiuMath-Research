import LiuLiuMath.CRC.Frame
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Algebra.Polynomial.Div

/-!
# Lattice coverage by the absolute constant coefficient

The expansion need not be a unit. A polynomial annihilating it suffices.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Polynomial
variable {L : Type*} [AddCommGroup L]

def absNorm (ρ : ℝ) : ℕ := ((minpoly ℤ ρ).coeff 0).natAbs

theorem polynomial_action (len : L →+ ℝ) (B : L →+ L) (ρ : ℝ)
    (scale : ∀ v, len (B v) = ρ * len v) (p : ℤ[X]) (v : L) :
    ∃ z, len z = aeval ρ p * len v := by
  have hp (n : ℕ) : len (itHom B n v) = ρ ^ n * len v := by
    induction n with
    | zero => rw [pow_zero,one_mul]; rfl
    | succ n ih => rw [it_succ, scale, ih, pow_succ', mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy⟩ := hq
    exact ⟨x+y, by rw [map_add, hx, hy, map_add, add_mul]⟩
  | monomial n k =>
    refine ⟨k • itHom B n v, ?_⟩
    rw [map_zsmul, zsmul_eq_mul, hp, aeval_monomial, mul_assoc, eq_intCast]

lemma coverage (len : L →+ ℝ) (faithful : Function.Injective len)
    (B : L →+ L) (ρ : ℝ) (scale : ∀ v, len (B v) = ρ * len v)
    (p : ℤ[X]) (root : aeval ρ p = 0) (v : L) :
    ∃ w, B w = (p.coeff 0).natAbs • v := by
  obtain ⟨q,hq⟩ := (Polynomial.X_dvd_sub_C (p := p))
  have h := congrArg (aeval ρ) hq
  rw [map_sub, root, aeval_C, map_mul, aeval_X, zero_sub, eq_intCast] at h
  obtain ⟨z,hz⟩ := polynomial_action len B ρ scale q v
  have he : B (-z) = p.coeff 0 • v := by
    apply faithful
    rw [map_neg, map_neg, scale, hz, ← mul_assoc, ← h, neg_mul, neg_neg,
      map_zsmul, zsmul_eq_mul]
  rcases le_or_gt 0 (p.coeff 0) with hp | hp
  · exact ⟨-z,by rw [he, ← natCast_zsmul,Int.natCast_natAbs,abs_of_nonneg hp]⟩
  · exact ⟨-(-z),by rw [map_neg, he, ← natCast_zsmul, Int.natCast_natAbs, abs_of_neg hp,
      neg_smul]⟩

theorem norm_coverage (len : L →+ ℝ) (faithful : Function.Injective len)
    (B : L →+ L) (ρ : ℝ) (scale : ∀ v, len (B v) = ρ * len v)
    (v : L) : ∃ w, B w = absNorm ρ • v :=
  coverage len faithful B ρ scale _ (minpoly.aeval ℤ ρ) v

end LiuLiuMath.CRC

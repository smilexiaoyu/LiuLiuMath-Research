import LiuLiuMath.CRC.ShiftPower
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# The algebraic degree suffices

Cayley–Hamilton on the integer length lattice gives the degree bound
without a separate normalization of the lengths in a number field.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Tiles
open Polynomial
variable {L T A G Y : Type*} [AddCommGroup L] [AddAction L T] (S : Tiles L T A)

lemma evaluate_length (p : ℤ[X]) (v : L) :
    S.D.len ((aeval S.B.toIntLinearMap p) v) = aeval S.ρ p * S.D.len v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,LinearMap.add_apply,map_add,hp,hq,map_add,add_mul]
  | monomial n k =>
    rw [aeval_monomial,aeval_monomial,mul_apply_eq_comp,Module.algebraMap_end_apply,
      map_zsmul,zsmul_eq_mul,pow_apply_eq_iterate,eq_intCast,mul_assoc]
    exact congrArg (fun x => (k:ℝ) * x) (S.length_iter n v)

variable [Finite A]

theorem degree_le : (minpoly ℤ S.ρ).natDegree ≤ Module.finrank ℤ L := by
  let : LinearOrder L := LinearOrder.lift' S.D.len S.D.faithful
  let : IsOrderedAddMonoid L :=
    Function.Injective.isOrderedAddMonoid S.D.len (map_add _) (fun {_ _} => Iff.rfl)
  let : Module.Finite ℤ L := Module.Finite.of_surjective _ (length_onto S.ℓ S.gen)
  let f := S.B.toIntLinearMap
  have he : aeval S.ρ f.charpoly = 0 := by
    have h := S.evaluate_length f.charpoly S.D.unit
    change S.D.len ((aeval f f.charpoly) S.D.unit) = _ at h
    rw [LinearMap.aeval_self_charpoly,LinearMap.zero_apply,map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right S.D.pos.ne'
  exact (natDegree_le_natDegree (minpoly.min ℤ S.ρ f.charpoly_monic he)).trans
    f.charpoly_natDegree.le

variable [MetricSpace G] [CompactSpace G] [TopologicalSpace Y] [CompactSpace Y]
    [FirstCountableTopology Y]

/-- A sufficient condition for the power version. The symbolic dimension,
the size of the given fibre and the absolute norm are computed quantities.
The geometric hypotheses are not discharged by this theorem. -/
theorem degree_fibre_power (D : Phase G) (g : Y → G) (hg : Continuous g)
    (a : G) [Nonempty {y // g y = a}] [Finite {y // g y = a}]
    (hρ : 1 < S.ρ) (prim : Primitive S.σ) (proper : ProperEnds S.σ)
    [Module.Finite ℚ (symbolic S.σ).Coinvariants]
    (dim : Module.finrank ℚ (symbolic S.σ).Coinvariants ≤ (minpoly ℤ S.ρ).natDegree)
    (P : Patch L A (Nat.card {y // g y = a})) (r : ℝ)
    (step : S.Compare D g (S.expand P) (S.ρ * r) P r)
    (shifts : ∀ j i, S.Compare D g (S.level j P) (S.height j r)
      (slide (S.ℓ i) (S.level j P)) (S.D.len (S.ℓ i) + S.height j r)) :
    ∃ k : ℕ, Nat.card {y // g y = a} ∣ absNorm S.ρ ^ k :=
  S.shift_fibre_power D g hg a hρ prim proper (dim.trans S.degree_le) P r step shifts

end LiuLiuMath.CRC.Tiles

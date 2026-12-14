import LiuLiuMath.CRC.SuspensionComparison
import LiuLiuMath.CRC.SuspensionDegree

/-!
# The degree bound with rational Čech cohomology of the real suspension

Both arrows in the comparison are constructed independently of dimension.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC

namespace Suspension
open scoped nonZeroDivisors

namespace Cech
variable (X : Type*) [TopologicalSpace X]

local instance localizedId : IsLocalizedModule ℤ⁰ (LinearMap.id : H X →ₗ[ℤ] H X) :=
  isLocalizedModule_id ℤ⁰ (H X) ℚ

/-- Rationalized circle homotopy classes map to the open-cover nerve quotient. -/
def comparison : H1 X →ₗ[ℚ] H X :=
  (IsLocalizedModule.map ℤ⁰ (TensorProduct.mk ℤ ℚ (IntegralH1 X) 1)
    (LinearMap.id : H X →ₗ[ℤ] H X) (integralComparison X)).toAddMonoidHom.toRatLinearMap

theorem comparison_injective : Function.Injective (comparison X) :=
  IsLocalizedModule.map_injective ℤ⁰ (TensorProduct.mk ℤ ℚ (IntegralH1 X) 1)
    (LinearMap.id : H X →ₗ[ℤ] H X) (integralComparison X) integralComparison_injective

theorem comparison_apply (f : C(X,Circle)) :
    comparison X (rationalize X (classMap X f)) = transitions X f :=
  IsLocalizedModule.map_apply ℤ⁰ (TensorProduct.mk ℤ ℚ (IntegralH1 X) 1)
    (LinearMap.id : H X →ₗ[ℤ] H X) (integralComparison X) (classMap X f)

end Cech

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {σ : A → List A} (r : Roof (Subshift σ))

def cechInclusion : (symbolic σ).Coinvariants →ₗ[ℚ] Cech.H (MappingTorus r) :=
  (Cech.comparison _).comp (inclusion r)

theorem cechInclusion_injective : Function.Injective (cechInclusion r) :=
  (Cech.comparison_injective _).comp (inclusion_injective r)

theorem cechInclusion_integral (w : C(Subshift σ, ℤ)) :
    cechInclusion r ((symbolic σ).differences.mkQ (integralLocal σ w)) =
      Cech.transitions _ (wind (symbolic σ).shift r w) := by
  rw [cechInclusion,LinearMap.comp_apply,inclusion_mk,weightClass_integral]
  exact Cech.comparison_apply _ _

theorem cech_finite [Module.Finite ℚ (Cech.H (MappingTorus r))] :
    Module.Finite ℚ (symbolic σ).Coinvariants :=
  Module.Finite.of_injective (cechInclusion r) (cechInclusion_injective r)

theorem cech_finrank_le [Module.Finite ℚ (Cech.H (MappingTorus r))] :
    Module.finrank ℚ (symbolic σ).Coinvariants ≤ Module.finrank ℚ (Cech.H (MappingTorus r)) :=
  LinearMap.finrank_le_finrank_of_injective (cechInclusion_injective r)

end Suspension

namespace Tiles
open Suspension
variable {L T A G Y : Type*} [AddCommGroup L] [AddAction L T]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] (S : Tiles L T A)

theorem cech_suspension_bound [Module.Finite ℚ (Cech.H S.suspension)]
    (dim : Module.finrank ℚ (Cech.H S.suspension) ≤ (minpoly ℤ S.ρ).natDegree) :
    Module.Finite ℚ (symbolic S.σ).Coinvariants ∧
    Module.finrank ℚ (symbolic S.σ).Coinvariants ≤ (minpoly ℤ S.ρ).natDegree :=
  ⟨cech_finite S.tileRoof,(cech_finrank_le S.tileRoof).trans dim⟩

variable [MetricSpace G] [CompactSpace G] [TopologicalSpace Y] [CompactSpace Y]
    [FirstCountableTopology Y]

theorem cech_degree_fibre_power (D : Phase G) (g : Y → G) (hg : Continuous g)
    (a : G) [Nonempty {y // g y = a}] [Finite {y // g y = a}]
    (hρ : 1 < S.ρ) (prim : Primitive S.σ) (proper : ProperEnds S.σ)
    [Module.Finite ℚ (Cech.H S.suspension)]
    (dim : Module.finrank ℚ (Cech.H S.suspension) ≤ (minpoly ℤ S.ρ).natDegree)
    (P : Patch L A (Nat.card {y // g y = a})) (r : ℝ)
    (step : S.Compare D g (S.expand P) (S.ρ * r) P r)
    (shifts : ∀ j i, S.Compare D g (S.level j P) (S.height j r)
      (slide (S.ℓ i) (S.level j P)) (S.D.len (S.ℓ i) + S.height j r)) :
    ∃ k : ℕ, Nat.card {y // g y = a} ∣ absNorm S.ρ ^ k := by
  obtain ⟨hf,hd⟩ := S.cech_suspension_bound dim
  exact S.degree_fibre_power D g hg a hρ prim proper hd P r step shifts

end Tiles
end LiuLiuMath.CRC

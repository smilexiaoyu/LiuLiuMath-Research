/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The adjoint-constructed bounded operator is exactly the ordinary Fubini
partial integral almost everywhere.  Thus no abstract operator substitutes
for the actual product-space integral in the spectral bridge.
-/
import ActualL2Operators

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace LiuLiuMath.Pisot79.SpectralBridge

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem cylinderLift_indicator (D : Set Y) (hD : MeasurableSet D)
    (A : Set X) (hA : MeasurableSet A) :
    cylinderLift μ ν D hD (oneIndicator μ A hA) =
      oneIndicator (μ.prod ν) (A ×ˢ D) (hA.prod hD) := by
  apply Lp.ext
  filter_upwards [cylinderLift_ae μ ν D hD (oneIndicator μ A hA),
    (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq_comp
      (oneIndicator_ae μ A hA),
    oneIndicator_ae (μ.prod ν) (A ×ˢ D) (hA.prod hD)] with z h₁ h₂ h₃
  rw [h₁, h₃]
  change (oneIndicator μ A hA) z.1 = A.indicator (fun _ => (1 : ℂ)) z.1 at h₂
  by_cases hx : z.1 ∈ A <;> by_cases hy : z.2 ∈ D <;> simp [hx, hy, h₂]

theorem oneIndicator_inner (A : Set X) (hA : MeasurableSet A) (f : L2C μ) :
    inner ℂ (oneIndicator μ A hA) f = ∫ x in A, f x ∂μ := by
  rw [L2.inner_def, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [oneIndicator_ae μ A hA] with x hx
  rw [hx]
  by_cases ha : x ∈ A <;> simp [ha]

theorem partialInner_setIntegral (D : Set Y) (hD : MeasurableSet D)
    (F : L2C (μ.prod ν)) (A : Set X) (hA : MeasurableSet A) :
    (∫ x in A, partialInner μ ν D hD F x ∂μ) =
      ∫ x in A, ∫ y in D, F (x, y) ∂ν ∂μ := by
  rw [← oneIndicator_inner μ A hA, partialInner,
    ContinuousLinearMap.adjoint_inner_right, cylinderLift_indicator,
    oneIndicator_inner]
  exact setIntegral_prod F
    (integrableOn_Lp_of_measure_ne_top F fact_one_le_two_ennreal.elim
      (measure_ne_top (μ.prod ν) (A ×ˢ D)))

/-- Almost-everywhere Fubini formula for the actual bounded partial inner product. -/
theorem partialInner_ae_integral (D : Set Y) (hD : MeasurableSet D)
    (F : L2C (μ.prod ν)) :
    partialInner μ ν D hD F =ᵐ[μ] fun x => ∫ y in D, F (x, y) ∂ν := by
  have hF : Integrable (F : X × Y → ℂ) (μ.prod ν) :=
    MemLp.integrable fact_one_le_two_ennreal.elim (Lp.memLp F)
  have hcut : Integrable ((Prod.snd ⁻¹' D).indicator (F : X × Y → ℂ)) (μ.prod ν) :=
    hF.indicator (hD.preimage measurable_snd)
  have hi : Integrable (fun x => ∫ y in D, F (x, y) ∂ν) μ := by
    convert hcut.integral_prod_left using 1
    funext x
    rw [← integral_indicator hD]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ D <;> simp [hy]
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A _ _ => integrableOn_Lp_of_measure_ne_top (partialInner μ ν D hD F)
      fact_one_le_two_ennreal.elim (measure_ne_top μ A))
    (fun _ _ _ => hi.integrableOn)
  intro A hA _
  exact partialInner_setIntegral μ ν D hD F A hA

end LiuLiuMath.Pisot79.SpectralBridge

#print axioms LiuLiuMath.Pisot79.SpectralBridge.partialInner_ae_integral

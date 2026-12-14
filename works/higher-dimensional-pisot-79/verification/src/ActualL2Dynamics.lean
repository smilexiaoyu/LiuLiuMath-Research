/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Actual Koopman pullbacks and the product/quotient partial-inner-product
intertwiner.  The hypotheses describe measurable actions and a geometric
factor map; they contain no spectral assertion.
-/
import ActualL2Operators

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace LiuLiuMath.Pisot79.SpectralBridge

section Actions

variable {H X : Type*} [AddGroup H] [MeasurableSpace X]
  (μ : Measure X) [AddAction H X] [MeasurableConstVAdd H X]
  [VAddInvariantMeasure H X μ]

/-- Composition by the genuine measurable, measure-preserving action. -/
def actionKoopman (t : H) : L2C μ →L[ℂ] L2C μ :=
  pullback (fun x : X => t +ᵥ x) (measurePreserving_vadd t μ)

theorem actionKoopman_adjoint (t : H) :
    (actionKoopman μ t).adjoint = actionKoopman μ (-t) := by
  apply pullback_adjoint_inverse
  funext x
  simp

end Actions

section Horizontal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [AddAction ℝ X] [MeasurableConstVAdd ℝ X] [VAddInvariantMeasure ℝ X μ]

def horizontalMap (t : ℝ) : X × Y → X × Y :=
  Prod.map (fun x => t +ᵥ x) id

theorem horizontal_preserving (t : ℝ) :
    MeasurePreserving (horizontalMap (X := X) (Y := Y) t) (μ.prod ν) (μ.prod ν) :=
  (measurePreserving_vadd t μ).prod (MeasurePreserving.id ν)

def horizontalKoopman (t : ℝ) : L2C (μ.prod ν) →L[ℂ] L2C (μ.prod ν) :=
  pullback (horizontalMap t) (horizontal_preserving μ ν t)

theorem horizontalKoopman_adjoint (t : ℝ) :
    (horizontalKoopman μ ν t).adjoint = horizontalKoopman μ ν (-t) := by
  apply pullback_adjoint_inverse
  funext z
  change (-t +ᵥ (t +ᵥ z.1), z.2) = z
  simp

theorem cylinderLift_intertwines (D : Set Y) (hD : MeasurableSet D) (t : ℝ) :
    (horizontalKoopman μ ν t).comp (cylinderLift μ ν D hD) =
      (cylinderLift μ ν D hD).comp (actionKoopman μ t) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [pullback_ae (horizontalMap t) (horizontal_preserving μ ν t)
      (cylinderLift μ ν D hD f),
    (horizontal_preserving μ ν t).quasiMeasurePreserving.ae_eq_comp
      (cylinderLift_ae μ ν D hD f),
    cylinderLift_ae μ ν D hD (actionKoopman μ t f),
    (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae_eq_comp
      (pullback_ae (fun x : X => t +ᵥ x) (measurePreserving_vadd t μ) f)]
    with z h₁ h₂ h₃ h₄
  change (actionKoopman μ t f) z.1 = f (t +ᵥ z.1) at h₄
  change (horizontalKoopman μ ν t (cylinderLift μ ν D hD f)) z =
    (cylinderLift μ ν D hD (actionKoopman μ t f)) z
  calc
    (horizontalKoopman μ ν t (cylinderLift μ ν D hD f)) z =
        (cylinderLift μ ν D hD f) (t +ᵥ z.1, z.2) := h₁
    _ = D.indicator (fun _ => f (t +ᵥ z.1)) z.2 := h₂
    _ = D.indicator (fun _ => (actionKoopman μ t f) z.1) z.2 := by rw [h₄]
    _ = (cylinderLift μ ν D hD (actionKoopman μ t f)) z := h₃.symm

theorem partialInner_intertwines (D : Set Y) (hD : MeasurableSet D) (t : ℝ) :
    (actionKoopman μ t).comp (partialInner μ ν D hD) =
      (partialInner μ ν D hD).comp (horizontalKoopman μ ν t) := by
  have h := congrArg ContinuousLinearMap.adjoint
    (cylinderLift_intertwines μ ν D hD (-t))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    horizontalKoopman_adjoint, actionKoopman_adjoint, neg_neg] at h
  exact h.symm

end Horizontal

section Quotient

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [AddAction ℝ X] [MeasurableConstVAdd ℝ X] [VAddInvariantMeasure ℝ X μ]
  [AddAction (ℝ × ℝ) Ω] [MeasurableConstVAdd (ℝ × ℝ) Ω]
  [VAddInvariantMeasure (ℝ × ℝ) Ω ν]

theorem quotient_pullback_intertwines (q : X × X → Ω)
    (hq : MeasurePreserving q (μ.prod μ) ν)
    (hequiv : ∀ (t : ℝ) (x y : X), q (t +ᵥ x, y) = (t, (0 : ℝ)) +ᵥ q (x, y))
    (t : ℝ) :
    (horizontalKoopman μ μ t).comp (pullback q hq) =
      (pullback q hq).comp (actionKoopman ν (t, (0 : ℝ))) := by
  unfold horizontalKoopman actionKoopman
  rw [← pullback_comp, ← pullback_comp]
  apply pullback_congr
  funext z
  exact hequiv t z.1 z.2

/-- Actual quotient pullback followed by a bounded partial inner product. -/
def quotientPartial (q : X × X → Ω) (hq : MeasurePreserving q (μ.prod μ) ν)
    (D : Set X) (hD : MeasurableSet D) : L2C ν →L[ℂ] L2C μ :=
  (partialInner μ μ D hD).comp (pullback q hq)

theorem quotientPartial_intertwines (q : X × X → Ω)
    (hq : MeasurePreserving q (μ.prod μ) ν)
    (hequiv : ∀ (t : ℝ) (x y : X), q (t +ᵥ x, y) = (t, (0 : ℝ)) +ᵥ q (x, y))
    (D : Set X) (hD : MeasurableSet D) (t : ℝ) :
    (actionKoopman μ t).comp (quotientPartial μ ν q hq D hD) =
      (quotientPartial μ ν q hq D hD).comp (actionKoopman ν (t, (0 : ℝ))) := by
  unfold quotientPartial
  calc
    (actionKoopman μ t).comp ((partialInner μ μ D hD).comp (pullback q hq)) =
        ((actionKoopman μ t).comp (partialInner μ μ D hD)).comp (pullback q hq) := by
      rw [ContinuousLinearMap.comp_assoc]
    _ = ((partialInner μ μ D hD).comp (horizontalKoopman μ μ t)).comp
        (pullback q hq) := by rw [partialInner_intertwines]
    _ = (partialInner μ μ D hD).comp
        ((horizontalKoopman μ μ t).comp (pullback q hq)) := by
      rw [ContinuousLinearMap.comp_assoc]
    _ = (partialInner μ μ D hD).comp
        ((pullback q hq).comp (actionKoopman ν (t, (0 : ℝ)))) := by
      rw [quotient_pullback_intertwines μ ν q hq hequiv]
    _ = ((partialInner μ μ D hD).comp (pullback q hq)).comp
        (actionKoopman ν (t, (0 : ℝ))) := by rw [ContinuousLinearMap.comp_assoc]

end Quotient

end LiuLiuMath.Pisot79.SpectralBridge

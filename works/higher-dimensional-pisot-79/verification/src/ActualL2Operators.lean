/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Concrete operators on complex L² of probability spaces.  These definitions use
mathlib's actual `Lp`, product measure and Hilbert adjoint.  No tiling-space or
spectral conclusion is assumed here.
-/
import NoncommutingSymmetry
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace LiuLiuMath.Pisot79.SpectralBridge

abbrev L2C {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℂ 2 μ

section Pullback

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}

/-- Actual composition on complex L², with its norm-preserving proof. -/
def pullback (q : X → Y) (hq : MeasurePreserving q μ ν) : L2C ν →L[ℂ] L2C μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ q hq).toContinuousLinearMap

theorem pullback_ae (q : X → Y) (hq : MeasurePreserving q μ ν) (f : L2C ν) :
    pullback q hq f =ᵐ[μ] f ∘ q :=
  Lp.coeFn_compMeasurePreserving f hq

theorem pullback_norm (q : X → Y) (hq : MeasurePreserving q μ ν) (f : L2C ν) :
    ‖pullback q hq f‖ = ‖f‖ := Lp.norm_compMeasurePreserving f hq

theorem pullback_comp (q : X → Y) (hq : MeasurePreserving q μ ν)
    (r : Y → Z) (hr : MeasurePreserving r ν ξ) :
    pullback (r ∘ q) (hr.comp hq) = (pullback q hq).comp (pullback r hr) := by
  apply ContinuousLinearMap.ext
  intro f
  exact Lp.compMeasurePreserving_comp_apply f hr hq

@[simp] theorem pullback_id : pullback (id : X → X) (MeasurePreserving.id μ) =
    ContinuousLinearMap.id ℂ (L2C μ) := by
  apply ContinuousLinearMap.ext
  intro f
  exact Lp.compMeasurePreserving_id_apply f

theorem pullback_congr {q r : X → Y} (hq : MeasurePreserving q μ ν)
    (hr : MeasurePreserving r μ ν) (h : q = r) : pullback q hq = pullback r hr := by
  subst r
  rfl

theorem pullback_indicator (q : X → Y) (hq : MeasurePreserving q μ ν)
    {s : Set Y} (hs : MeasurableSet s) (hνs : ν s ≠ ∞) :
    pullback q hq (indicatorConstLp 2 hs hνs (1 : ℂ)) =
      indicatorConstLp 2 (hs.preimage hq.measurable)
        (by rwa [hq.measure_preimage hs.nullMeasurableSet]) (1 : ℂ) := rfl

theorem pullback_adjoint_inverse {q r : X → X}
    (hq : MeasurePreserving q μ μ) (hr : MeasurePreserving r μ μ)
    (hrq : r ∘ q = id) :
    (pullback q hq).adjoint = pullback r hr := by
  have hright : (pullback q hq).comp (pullback r hr) =
      ContinuousLinearMap.id ℂ (L2C μ) := by
    rw [← pullback_comp]
    simpa using pullback_congr (hr.comp hq) (MeasurePreserving.id μ) hrq
  have hleft := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ q hq).adjoint_comp_self
  change (pullback q hq).adjoint.comp (pullback q hq) = 1 at hleft
  calc
    (pullback q hq).adjoint = (pullback q hq).adjoint.comp
        (ContinuousLinearMap.id ℂ (L2C μ)) := by simp
    _ = (pullback q hq).adjoint.comp
        ((pullback q hq).comp (pullback r hr)) := by rw [hright]
    _ = ((pullback q hq).adjoint.comp (pullback q hq)).comp
        (pullback r hr) := by rw [ContinuousLinearMap.comp_assoc]
    _ = pullback r hr := by rw [hleft]; rfl

end Pullback

section Cut

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Multiplication by a measurable set indicator on actual L². -/
def cutLinear (s : Set X) (hs : MeasurableSet s) : L2C μ →ₗ[ℂ] L2C μ where
  toFun f := ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (f := s.indicator (f + g))
        ((Lp.memLp (f + g)).indicator hs.nullMeasurableSet),
      Lp.coeFn_add f g,
      Lp.coeFn_add (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f))
        (((Lp.memLp g).indicator hs.nullMeasurableSet).toLp (s.indicator g)),
      MemLp.coeFn_toLp ((Lp.memLp f).indicator hs.nullMeasurableSet),
      MemLp.coeFn_toLp ((Lp.memLp g).indicator hs.nullMeasurableSet)] with x h₁ h₂ h₃ h₄ h₅
    change (((Lp.memLp (f + g)).indicator hs.nullMeasurableSet).toLp
        (s.indicator (f + g))) x =
      ((((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)) +
        (((Lp.memLp g).indicator hs.nullMeasurableSet).toLp (s.indicator g))) x
    rw [h₁, h₃]
    simp only [Pi.add_apply]
    rw [h₄, h₅]
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx]
      exact h₂
    · simp only [Set.indicator_of_notMem hx, zero_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (f := s.indicator (c • f))
        ((Lp.memLp (c • f)).indicator hs.nullMeasurableSet),
      Lp.coeFn_smul c f,
      Lp.coeFn_smul c (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)),
      MemLp.coeFn_toLp ((Lp.memLp f).indicator hs.nullMeasurableSet)] with x h₁ h₂ h₃ h₄
    by_cases hx : x ∈ s <;> simp [hx, h₁, h₂, h₃, h₄]

theorem cutLinear_norm_le (s : Set X) (hs : MeasurableSet s) (f : L2C μ) :
    ‖cutLinear s hs f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
    (eLpNorm_indicator_le f hs.nullMeasurableSet)

def cut (s : Set X) (hs : MeasurableSet s) : L2C μ →L[ℂ] L2C μ :=
  (cutLinear s hs).mkContinuous 1 (by
    intro f
    simpa using cutLinear_norm_le s hs f)

theorem cut_ae (s : Set X) (hs : MeasurableSet s) (f : L2C μ) :
    cut s hs f =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator hs.nullMeasurableSet)

theorem cut_norm_le (s : Set X) (hs : MeasurableSet s) (f : L2C μ) :
    ‖cut s hs f‖ ≤ ‖f‖ := cutLinear_norm_le s hs f

theorem cut_inner (s : Set X) (hs : MeasurableSet s) (f g : L2C μ) :
    inner ℂ (cut s hs f) g = inner ℂ f (cut s hs g) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cut_ae s hs f, cut_ae s hs g] with x hf hg
  rw [hf, hg]
  by_cases hx : x ∈ s <;> simp [hx]

theorem cut_adjoint (s : Set X) (hs : MeasurableSet s) :
    (cut (μ := μ) s hs).adjoint = cut s hs := by
  symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).2 (cut_inner s hs)

theorem cut_indicator (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) :
    cut s hs (indicatorConstLp 2 ht hμt (1 : ℂ)) =
      indicatorConstLp 2 (hs.inter ht) (by finiteness) (1 : ℂ) := by
  apply Lp.ext
  filter_upwards [cut_ae s hs (indicatorConstLp 2 ht hμt (1 : ℂ)),
    (indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hμt) (c := (1 : ℂ))),
    (indicatorConstLp_coeFn (p := 2) (hs := hs.inter ht)
      (hμs := (by finiteness : μ (s ∩ t) ≠ ∞)) (c := (1 : ℂ)))] with x h₁ h₂ h₃
  rw [h₁, h₃]
  by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [hx, hy, h₂]

end Cut

section Indicator

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A measurable-set cylinder as an actual complex L² element. -/
def oneIndicator (s : Set X) (hs : MeasurableSet s) : L2C μ :=
  indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)

theorem oneIndicator_ae (s : Set X) (hs : MeasurableSet s) :
    oneIndicator μ s hs =ᵐ[μ] s.indicator fun _ => (1 : ℂ) :=
  indicatorConstLp_coeFn

theorem oneIndicator_ne_zero (s : Set X) (hs : MeasurableSet s) (hpos : μ s ≠ 0) :
    oneIndicator μ s hs ≠ 0 := by
  intro h
  have hh : indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ) =
      indicatorConstLp 2 MeasurableSet.empty (by simp : μ ∅ ≠ ∞) (1 : ℂ) := by
    simpa [oneIndicator] using h
  have hsets : s =ᵐ[μ] (∅ : Set X) :=
    (indicatorConstLp_inj hs _ MeasurableSet.empty _ (one_ne_zero : (1 : ℂ) ≠ 0)).1 hh
  exact hpos ((measure_congr hsets).trans (measure_empty))

end Indicator

section PartialInner

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The actual function `(x,y) ↦ f(x) 1_D(y)` in complex product L². -/
def cylinderLift (D : Set Y) (hD : MeasurableSet D) : L2C μ →L[ℂ] L2C (μ.prod ν) :=
  (cut (Prod.snd ⁻¹' D) (hD.preimage measurable_snd)).comp
    (pullback Prod.fst measurePreserving_fst)

theorem cylinderLift_ae (D : Set Y) (hD : MeasurableSet D) (f : L2C μ) :
    cylinderLift μ ν D hD f =ᵐ[μ.prod ν]
      fun z => D.indicator (fun _ => f z.1) z.2 := by
  filter_upwards [cut_ae (Prod.snd ⁻¹' D) (hD.preimage measurable_snd)
      (pullback Prod.fst measurePreserving_fst f),
    pullback_ae (μ := μ.prod ν) (ν := μ) Prod.fst measurePreserving_fst f] with z hz hf
  change (cut (Prod.snd ⁻¹' D) (hD.preimage measurable_snd)
    (pullback Prod.fst measurePreserving_fst f)) z = _
  rw [hz]
  by_cases h : z.2 ∈ D <;> simp [h, hf]

theorem cylinderLift_norm_le (D : Set Y) (hD : MeasurableSet D) (f : L2C μ) :
    ‖cylinderLift μ ν D hD f‖ ≤ ‖f‖ := by
  exact (cut_norm_le (Prod.snd ⁻¹' D) (hD.preimage measurable_snd)
    (pullback (μ := μ.prod ν) Prod.fst measurePreserving_fst f)).trans_eq
      (pullback_norm _ _ f)

/-- Bounded partial inner product with `1_D`, constructed on genuine product L².
The adjoint characterizes the integral against the second-variable indicator. -/
def partialInner (D : Set Y) (hD : MeasurableSet D) :
    L2C (μ.prod ν) →L[ℂ] L2C μ :=
  (cylinderLift μ ν D hD).adjoint

theorem partialInner_inner (D : Set Y) (hD : MeasurableSet D)
    (f : L2C μ) (F : L2C (μ.prod ν)) :
    inner ℂ f (partialInner μ ν D hD F) =
      ∫ z, inner ℂ (D.indicator (fun _ => f z.1) z.2) (F z) ∂μ.prod ν := by
  rw [partialInner, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cylinderLift_ae μ ν D hD f] with z hz
  rw [hz]

theorem partialInner_eq_of_cut_eq (D : Set Y) (hD : MeasurableSet D)
    {F G : L2C (μ.prod ν)}
    (h : cut (Prod.snd ⁻¹' D) (hD.preimage measurable_snd) F =
      cut (Prod.snd ⁻¹' D) (hD.preimage measurable_snd) G) :
    partialInner μ ν D hD F = partialInner μ ν D hD G := by
  unfold partialInner cylinderLift
  rw [ContinuousLinearMap.adjoint_comp, cut_adjoint]
  exact congrArg
    (fun z : L2C (μ.prod ν) =>
      (pullback (μ := μ.prod ν) (ν := μ) Prod.fst measurePreserving_fst).adjoint z) h

/-- The partial inner product of a product-set indicator is the expected
intersection measure times the first-coordinate indicator. -/
theorem partialInner_rectangle (D B : Set Y) (A : Set X)
    (hD : MeasurableSet D) (hB : MeasurableSet B) (hA : MeasurableSet A) :
    partialInner μ ν D hD (oneIndicator (μ.prod ν) (A ×ˢ B) (hA.prod hB)) =
      (ν.real (D ∩ B) : ℂ) • oneIndicator μ A hA := by
  apply ext_inner_left ℂ
  intro f
  rw [partialInner_inner, inner_smul_right]
  have hprod : (∫ z, inner ℂ (D.indicator (fun _ => f z.1) z.2)
      (oneIndicator (μ.prod ν) (A ×ˢ B) (hA.prod hB) z) ∂μ.prod ν) =
      ∫ z, (inner ℂ (f z.1) (A.indicator (fun _ => (1 : ℂ)) z.1)) *
        ((D ∩ B).indicator (fun _ => (1 : ℂ)) z.2) ∂μ.prod ν := by
    apply integral_congr_ae
    filter_upwards [oneIndicator_ae (μ.prod ν) (A ×ˢ B) (hA.prod hB)] with z hz
    rw [hz]
    by_cases hx : z.1 ∈ A <;> by_cases hy : z.2 ∈ B <;> by_cases hd : z.2 ∈ D <;>
      simp [hx, hy, hd]
  rw [hprod, integral_prod_mul (μ := μ) (ν := ν)
    (fun x : X => inner ℂ (f x) (A.indicator (fun _ => (1 : ℂ)) x))
    ((D ∩ B).indicator (fun _ => (1 : ℂ))), integral_indicator (hD.inter hB)]
  have hi : (∫ y in D ∩ B, (1 : ℂ) ∂ν) = (ν.real (D ∩ B) : ℂ) := by simp
  rw [hi]
  have hf : (∫ x, inner ℂ (f x) (A.indicator (fun _ => (1 : ℂ)) x) ∂μ) =
      inner ℂ f (oneIndicator μ A hA) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [oneIndicator_ae μ A hA] with x hx
    rw [hx]
  rw [hf, mul_comm]

end PartialInner

end LiuLiuMath.Pisot79.SpectralBridge

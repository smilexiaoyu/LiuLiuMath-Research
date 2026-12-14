/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The diagonal cylinder calculation on actual product L².  The hypothesis is a
pointwise geometric statement about the original cylinder on the quotient.
-/
import ActualL2Operators

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace LiuLiuMath.Pisot79.SpectralBridge

section Cylinder

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The local label rule needed on the slice where the second tiling lies in D.
For the actual construction this is precisely `g⁻¹ h = 1` with `h = 1`. -/
theorem partialInner_quotient_cylinder
    (q : X × X → Ω) (hq : MeasurePreserving q (μ.prod μ) ν)
    (D : Set X) (hD : MeasurableSet D) (E : Set Ω) (hE : MeasurableSet E)
    (hselect : ∀ x y, y ∈ D → (q (x, y) ∈ E ↔ x ∈ D)) :
    partialInner μ μ D hD (pullback q hq (oneIndicator ν E hE)) =
      (μ.real D : ℂ) • oneIndicator μ D hD := by
  have hset : (Prod.snd ⁻¹' D) ∩ (q ⁻¹' E) = D ×ˢ D := by
    ext z
    constructor
    · rintro ⟨hy, hqE⟩
      exact ⟨(hselect z.1 z.2 hy).1 hqE, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hy, (hselect z.1 z.2 hy).2 hx⟩
  have hset' : (Prod.snd ⁻¹' D) ∩ (D ×ˢ D) = D ×ˢ D := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  have hcut : cut (Prod.snd ⁻¹' D) (hD.preimage measurable_snd)
      (pullback q hq (oneIndicator ν E hE)) =
      cut (Prod.snd ⁻¹' D) (hD.preimage measurable_snd)
        (oneIndicator (μ.prod μ) (D ×ˢ D) (hD.prod hD)) := by
    unfold oneIndicator
    rw [pullback_indicator, cut_indicator, cut_indicator]
    simp only [hset, hset']
  calc
    partialInner μ μ D hD (pullback q hq (oneIndicator ν E hE)) =
        partialInner μ μ D hD (oneIndicator (μ.prod μ) (D ×ˢ D) (hD.prod hD)) :=
      partialInner_eq_of_cut_eq μ μ D hD hcut
    _ = (μ.real D : ℂ) • oneIndicator μ D hD := by
      simpa using partialInner_rectangle μ μ D D D hD hD hD

end Cylinder

end LiuLiuMath.Pisot79.SpectralBridge

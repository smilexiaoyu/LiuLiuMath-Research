/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The original legal rectangle hull has the unique probability obtained by
pushing forward the independent product probability.  The maps and action
are the literal native local-matching hull and R² anchor translations.
-/
import FiniteOrbitUniqueMeasure
import ProductUniqueMeasure
import OriginalHullSpectrum

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Topology
open LiuLiuMath.Pisot79.SpectralBridge
open Pisot79.CechBridge Pisot79.Rule

namespace Pisot79.Native

def originalOrbitQuotient : OrbitQuotient G (X := X × X) (Y := Omega) where
  map := ⟨nativeMap, continuous_nativeMap⟩
  isQuotientMap := by
    exact nativeHomeomorph.isQuotientMap.comp quotientMap_isQuotientMap
  continuous_smul g :=
    ((deck g).continuous.comp continuous_fst).prodMk
      ((deck g).continuous.comp continuous_snd)
  orbit_iff p q := by
    change nativeMap p = nativeMap q ↔ ∃ g : G, q = g • p
    rw [nativeMap_fibres]
    exact ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩

def independentHomeomorph (t : Plane) : (X × X) ≃ₜ (X × X) :=
  (Homeomorph.vadd t.1 : X ≃ₜ X).prodCongr (Homeomorph.vadd t.2 : X ≃ₜ X)

def originalTranslationHomeomorph (t : Plane) : Omega ≃ₜ Omega :=
  Homeomorph.vadd t

theorem nativeMap_product_preserving (μ : Measure X) :
    MeasurePreserving nativeMap (μ.prod μ) (originalMeasure μ) := by
  have h := conjugateQuotientMap_preserving nativeHomeomorph.symm.toMeasurableEquiv μ
  exact h

theorem originalMeasure_eq_pushforward (μ : Measure X) :
    originalMeasure μ = (μ.prod μ).map nativeMap :=
  (nativeMap_product_preserving μ).map_eq.symm

theorem originalMeasure_unique (μ : Measure X)
    [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]
    (hunique : UniqueFlowProbability μ)
    (ν : Measure Omega) [IsProbabilityMeasure ν]
    (hinv : ∀ t : Plane, MeasurePreserving (fun T : Omega => t +ᵥ T) ν ν) :
    ν = originalMeasure μ := by
  have he := originalOrbitQuotient.unique_probability_factor
    independentHomeomorph originalTranslationHomeomorph
    (fun t g p => by
      apply Prod.ext
      · exact (deck_flow g t.1 p.1).symm
      · exact (deck_flow g t.2 p.2).symm)
    (fun t p => nativeMap_physical t p.1 p.2)
    (μ.prod μ)
    (fun η hη hηinv => by
      letI : IsProbabilityMeasure η := hη
      exact independent_product_unique μ hunique η hηinv)
    ν hinv
  exact he.trans (nativeMap_product_preserving μ).map_eq

#print axioms nativeMap_product_preserving
#print axioms originalMeasure_unique

end Pisot79.Native

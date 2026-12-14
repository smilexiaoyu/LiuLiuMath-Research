/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Closed concrete spectral endpoint.  The native invariant probability is
constructed from the proved primitive recognizable twelve-letter system;
the physical rectangle hull, its action, and its central cylinder are the
literal native objects.  There are no external hypotheses in the theorems.
-/
import OriginalHullSpectrum
import NativeUniqueMeasure

noncomputable section

open Set MeasureTheory
open LiuLiuMath.Pisot79.SpectralBridge
open LiuLiuMath.Pisot79.NativeMeasure

namespace Pisot79.Native

abbrev originalInvariantProbability : Measure Omega := originalMeasure nativeMeasure

theorem original_aa_e_indicator_outside_eigenspan :
    oneIndicator originalInvariantProbability originalCentralCylinder
      originalCentralCylinder_measurable ∉
      closure (Submodule.span ℂ (CharacterEigenvectors (H := Plane)
        originalInvariantProbability) : Set (Lp ℂ 2 originalInvariantProbability)) :=
  original_central_indicator_not_mem_character_closure nativeMeasure nativeMeasure_unique

theorem original_R2_complex_L2_not_pure_discrete :
    ¬ Dense (Submodule.span ℂ (CharacterEigenvectors (H := Plane)
      originalInvariantProbability) : Set (Lp ℂ 2 originalInvariantProbability)) :=
  original_translation_not_pure_discrete nativeMeasure nativeMeasure_unique

end Pisot79.Native

#print axioms Pisot79.Native.original_aa_e_indicator_outside_eigenspan
#print axioms Pisot79.Native.original_R2_complex_L2_not_pure_discrete

/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The concrete probability in the original complex-L² spectral endpoint
is precisely the unique invariant probability of the original R² action.
-/
import OriginalUniqueMeasure
import OriginalHullEndpoint

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open LiuLiuMath.Pisot79.NativeMeasure

namespace Pisot79.Native

theorem originalInvariantProbability_unique (ν : Measure Omega)
    [IsProbabilityMeasure ν] [VAddInvariantMeasure Plane Omega ν] :
    ν = originalInvariantProbability :=
  originalMeasure_unique nativeMeasure nativeMeasure_unique ν
    (fun t => measurePreserving_vadd t ν)

theorem original_unique_invariant_probability :
    ∃! ν : Measure Omega,
      IsProbabilityMeasure ν ∧ VAddInvariantMeasure Plane Omega ν := by
  refine ⟨originalInvariantProbability, ⟨inferInstance, inferInstance⟩, ?_⟩
  intro ν hν
  letI : IsProbabilityMeasure ν := hν.1
  letI : VAddInvariantMeasure Plane Omega ν := hν.2
  exact originalInvariantProbability_unique ν

#print axioms originalInvariantProbability_unique
#print axioms original_unique_invariant_probability

end Pisot79.Native

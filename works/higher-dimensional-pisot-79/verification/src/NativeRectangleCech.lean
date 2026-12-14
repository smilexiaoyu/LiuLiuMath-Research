/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The endpoint is the original 24-letter legal rectangle hull, equipped
with its actual local-matching topology.  Its Čech group remains the
standard all-open-cover rational Čech group throughout this file.
-/
import NativeBaseCech
import CechHomeomorph
import CellularCoordinates
import NativeHomeomorph

noncomputable section
set_option autoImplicit false

open LiuLiuMath.CRC.Suspension Pisot79.Rule Pisot79.CechBridge

namespace Pisot79.Native

/-- Actual horizontal A/B and vertical A/B count classes on the original
legal rectangle space. -/
def rectangleCechEquiv :
    ((Letter → ℚ) × (Letter → ℚ)) ≃ₗ[ℚ] Cech.H Omega :=
  nativeFourLetterCechEquiv.trans (cechHomeomorphPull nativeHomeomorph.symm)

theorem rectangleCech_finrank : Module.finrank ℚ (Cech.H Omega) = 4 := by
  rw [← rectangleCechEquiv.finrank_eq]
  simp [show Fintype.card Letter = 2 from by decide]

/-- The verified finite cellular group maps to the genuine standard Čech
group of the original legal rectangle hull, using its actual count classes. -/
def finiteComplexToOriginalCech : Pisot79.Finite.CellularH1 ≃ₗ[ℚ] Cech.H Omega :=
  Pisot79.CellularBridge.cellularWeightsEquiv.trans rectangleCechEquiv

theorem finiteComplexToOriginalCech_weights
    (w : (Letter → ℚ) × (Letter → ℚ)) :
    finiteComplexToOriginalCech
      (Pisot79.Finite.exactClasses.mkQ (Pisot79.CellularBridge.weightedClosed w)) =
        rectangleCechEquiv w := by
  change rectangleCechEquiv
    (Pisot79.CellularBridge.cellularWeightsEquiv
      (Pisot79.Finite.exactClasses.mkQ (Pisot79.CellularBridge.weightedClosed w))) = _
  rw [Pisot79.CellularBridge.cellularWeightsEquiv_weightedClosed]

#print axioms rectangleCechEquiv
#print axioms rectangleCech_finrank
#print axioms finiteComplexToOriginalCech
#print axioms finiteComplexToOriginalCech_weights

end Pisot79.Native

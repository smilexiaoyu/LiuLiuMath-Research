/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Standard rational Čech H¹ of the actual Fibonacci-power physical hull.
The two generators are the actual A/B letter-count cochains.  The proof
uses the proved clopen physical towers, proper boundary collars and the
explicit inverse of the actual counting matrix.
-/
import ProperPhysicalCollars
import FibonacciCounting
import NativeBaseRecognition
import NativeCech

noncomputable section
set_option autoImplicit false

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open Pisot79.Rule Pisot79.Rule.Letter Pisot79.CechBridge

namespace Pisot79.Native

theorem base_images_at_least_two (a : Letter) : 2 ≤ (base.σ a).length := by
  change 2 ≤ (Rule.word a).length
  cases a <;> decide

/-- The complete tower, instantiated on the original legal physical base. -/
def baseProperTower : ProperWordTower base.σ :=
  PhysicalTower.properWordTower flowY_physical
    LiuLiuMath.Pisot79.BaseRecognition.dilation
    LiuLiuMath.Pisot79.BaseRecognition.dilation_bijective
    LiuLiuMath.Pisot79.BaseRecognition.atlas
    LiuLiuMath.Pisot79.BaseRecognition.base_proper base_images_at_least_two

/-- Letter weights give all and only the standard rational Čech classes.
The map is the actual local letter cochain followed by the suspension
comparison; no arbitrary vector-space isomorphism is chosen. -/
def baseCechEquiv : (Letter → ℚ) ≃ₗ[ℚ] Cech.H Y :=
  baseProperTower.cechEquiv base.physicalRoof
    FibonacciCounting.actual_counts_surjective FibonacciCounting.actual_counts_zero

theorem baseCechEquiv_apply (w : Letter → ℚ) :
    baseCechEquiv w = Suspension.cechEquiv base.physicalRoof
      (WordTower.letterClassMap (σ := base.σ) w) := rfl

/-- The four generators are the horizontal and vertical actual A/B counts. -/
def nativeFourLetterCechEquiv :
    ((Letter → ℚ) × (Letter → ℚ)) ≃ₗ[ℚ]
      Cech.H (Quotient (MulAction.orbitRel G (X × X))) :=
  (baseCechEquiv.prodCongr baseCechEquiv).trans nativeDiagonalCechEquiv.symm

theorem baseCech_finrank : Module.finrank ℚ (Cech.H Y) = 2 := by
  rw [← baseCechEquiv.finrank_eq]
  simp [show Fintype.card Letter = 2 from by decide]

theorem nativeDiagonalCech_finrank :
    Module.finrank ℚ (Cech.H (Quotient (MulAction.orbitRel G (X × X)))) = 4 := by
  rw [← nativeFourLetterCechEquiv.finrank_eq]
  simp [show Fintype.card Letter = 2 from by decide]

#print axioms baseProperTower
#print axioms baseCechEquiv
#print axioms baseCech_finrank
#print axioms nativeFourLetterCechEquiv
#print axioms nativeDiagonalCech_finrank

end Pisot79.Native

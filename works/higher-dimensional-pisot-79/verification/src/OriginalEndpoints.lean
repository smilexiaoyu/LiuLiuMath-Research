/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The two requested interfaces meet at the same independently defined full
legal rectangle hull, with its ordinary topology, actual translations and
constructed invariant probability.  No bridge or spectral conclusion is
assumed in these concrete statements.
-/
import NativeRectangleCech
import OriginalHullEndpoint
import GeometricRuleProperties
import FiniteLocalComplexity

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open LiuLiuMath.CRC.Suspension
open LiuLiuMath.Pisot79.SpectralBridge

namespace Pisot79.Native

/-- The closed cohomology and complex-L² endpoints concern exactly the same
original legal tiling space and its literal two-dimensional translations. -/
theorem original_space_cech_four_and_nonpure :
    Module.finrank ℚ (Cech.H Omega) = 4 ∧
      ¬ Dense (Submodule.span ℂ (CharacterEigenvectors (H := Plane)
        originalInvariantProbability) : Set (Lp ℂ 2 originalInvariantProbability)) :=
  ⟨rectangleCech_finrank, original_R2_complex_L2_not_pure_discrete⟩

/-- Geometric primitivity, genuine FLC, standard Čech rank and the actual
complex-L² obstruction, all for the fixed original rule and original hull. -/
theorem original_rule_and_space_certificate :
    (∀ a b : Rule.RectangleLabel, ∃ u : Plane,
      (b, u) ∈ rectangleIterate 2 a) ∧
    (∀ R : ℝ, (anchoredPatches R).Finite) ∧
    Module.finrank ℚ (Cech.H Omega) = 4 ∧
    ¬ Dense (Submodule.span ℂ (CharacterEigenvectors (H := Plane)
      originalInvariantProbability) : Set (Lp ℂ 2 originalInvariantProbability)) :=
  ⟨original_rule_primitive, finite_local_complexity,
    rectangleCech_finrank, original_R2_complex_L2_not_pure_discrete⟩

#print axioms original_space_cech_four_and_nonpure
#print axioms original_rule_and_space_certificate
#check @original_space_cech_four_and_nonpure
#check @original_rule_and_space_certificate

end Pisot79.Native

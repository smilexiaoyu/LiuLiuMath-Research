/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The actual central A_e interval cylinder and central (A,A,e) rectangle
cylinder, on the original-length native legal hull and its standard diagonal
quotient.  Ergodicity, deck invariance, and positive cylinder measure follow
from the unique invariant probability; no spectral conclusion is assumed.
-/
import NativeOmegaQ
import Cylinder
import MinimalMeasure
import UniqueMeasureSymmetry
import DiagonalQuotientSpectrum

noncomputable section

open Set MeasureTheory Topology
open LiuLiuMath.Pisot79.SpectralBridge

namespace Pisot79.Native

theorem centralD_deckSet (g : Rule.G) :
    deckSet g centralD = deck g '' centralD := by
  ext x
  constructor
  · intro hx
    refine ⟨g⁻¹ • x, hx, ?_⟩
    change g • (g⁻¹ • x) = x
    simp
  · rintro ⟨y, hy, rfl⟩
    change g⁻¹ • (g • y) ∈ centralD
    simpa using hy

theorem centralD_deckSet_disjoint (g h : Rule.G) (hne : g ≠ h) :
    Disjoint (deckSet g centralD) (deckSet h centralD) := by
  rw [centralD_deckSet, centralD_deckSet]
  exact centralD_deck_pairwise_disjoint hne

def centralQuotientCylinder : Set OmegaQ := diagonalCylinder Rule.G centralD

theorem centralQuotientCylinder_measurable : MeasurableSet centralQuotientCylinder :=
  diagonalCylinder_measurable centralD_isOpen.measurableSet

theorem centralD_positive (μ : Measure X) [IsProbabilityMeasure μ]
    [VAddInvariantMeasure ℝ X μ] : μ centralD ≠ 0 := by
  letI : μ.IsOpenPosMeasure := invariant_probability_full_support μ flowX_minimal
  exact centralD_isOpen.measure_ne_zero μ centralD_nonempty

/-- The specified local rectangle indicator is outside the genuine continuous
R²-character eigenfunction closure in actual complex L² of the quotient. -/
theorem native_central_indicator_not_mem_character_closure
    (μ : Measure X) [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]
    (hunique : UniqueFlowProbability μ) :
    oneIndicator (quotientMeasure μ) centralQuotientCylinder
      centralQuotientCylinder_measurable ∉
      closure (Submodule.span ℂ (CharacterEigenvectors (H := ℝ × ℝ)
        (quotientMeasure μ)) : Set (L2C (quotientMeasure μ))) := by
  letI : ErgodicVAdd ℝ X μ := unique_probability_ergodic μ hunique
  letI : SMulInvariantMeasure Rule.G X μ :=
    unique_probability_deck_invariant μ hunique deck_flow
  exact orbit_quotient_cylinder_not_mem_character_closure μ Rule.a Rule.b
    Rule.a_b_noncommute centralD centralD_isOpen.measurableSet
    (centralD_positive μ) centralD_deckSet_disjoint

theorem native_character_eigenvectors_not_dense
    (μ : Measure X) [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]
    (hunique : UniqueFlowProbability μ) :
    ¬ Dense (Submodule.span ℂ (CharacterEigenvectors (H := ℝ × ℝ)
      (quotientMeasure μ)) : Set (L2C (quotientMeasure μ))) := by
  intro hdense
  apply native_central_indicator_not_mem_character_closure μ hunique
  rw [hdense.closure_eq]
  trivial

end Pisot79.Native

#print axioms Pisot79.Native.centralD_positive
#print axioms Pisot79.Native.native_central_indicator_not_mem_character_closure
#print axioms Pisot79.Native.native_character_eigenvectors_not_dense

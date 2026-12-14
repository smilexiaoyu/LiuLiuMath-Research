/-
Copyright (c) 2026 Chunqing Liu and Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Literal original legal rectangle hull, ordinary local matching topology,
actual anchor translations, and complex L².  The witness is the geometric
central (A,A,e) rectangle cylinder itself, not a renamed quotient observable.
-/
import NativeHomeomorph
import NativeConjugateSpectrum

noncomputable section

open Set MeasureTheory Topology
open LiuLiuMath.Pisot79.SpectralBridge

namespace Pisot79.Native

def originalCentralCylinder : Set Omega := {T | centralRectangle T.val}

theorem centralD_deckSet_eq_cylinder (g : Rule.G) :
    deckSet g centralD = centralCylinder g := by
  rw [centralD_deckSet]
  simpa only [centralD, mul_one] using centralCylinder_deck g 1

theorem centralQuotientCylinder_project (p : X × X) :
    quotientMap p ∈ centralQuotientCylinder ↔ centralRectangle (rectanglePatch p) := by
  change p ∈ diagonalProjection Rule.G X ⁻¹' diagonalCylinder Rule.G centralD ↔ _
  rw [diagonalCylinder_preimage, centralRectangle_iff]
  simp only [mem_iUnion, mem_prod, centralD_deckSet_eq_cylinder]

theorem conjugateCylinder_eq_original :
    conjugateCylinder nativeHomeomorph.symm.toMeasurableEquiv = originalCentralCylinder := by
  ext T
  obtain ⟨p, rfl⟩ := nativeMap_surjective T
  change nativeHomeomorph.symm (nativeMap p) ∈ centralQuotientCylinder ↔
    centralRectangle (rectanglePatch p)
  rw [← nativeHomeomorph_project p, nativeHomeomorph.symm_apply_apply]
  exact centralQuotientCylinder_project p

theorem originalCentralCylinder_measurable : MeasurableSet originalCentralCylinder := by
  rw [← conjugateCylinder_eq_original]
  exact conjugateCylinder_measurable _

def originalMeasure (μ : Measure X) : Measure Omega :=
  conjugateMeasure nativeHomeomorph.symm.toMeasurableEquiv μ

instance (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (originalMeasure μ) := by
  unfold originalMeasure
  infer_instance

instance (μ : Measure X) [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ] :
    VAddInvariantMeasure Plane Omega (originalMeasure μ) :=
  inverseTransport_invariant nativeHomeomorph.symm.toMeasurableEquiv
    (quotientMeasure μ) nativeHomeomorph_symm_physical

theorem original_central_indicator_not_mem_character_closure
    (μ : Measure X) [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]
    (hunique : UniqueFlowProbability μ) :
    oneIndicator (originalMeasure μ) originalCentralCylinder
      originalCentralCylinder_measurable ∉
      closure (Submodule.span ℂ (CharacterEigenvectors (H := Plane)
        (originalMeasure μ)) : Set (L2C (originalMeasure μ))) := by
  letI : ErgodicVAdd ℝ X μ := unique_probability_ergodic μ hunique
  letI : SMulInvariantMeasure Rule.G X μ :=
    unique_probability_deck_invariant μ hunique deck_flow
  apply diagonal_cylinder_not_mem_character_closure μ (originalMeasure μ)
    deck_flow Rule.a Rule.b centralD centralD_isOpen.measurableSet
    (centralD_positive μ)
    (centralD_deckSet_disjoint (Rule.a * Rule.b) (Rule.b * Rule.a) Rule.a_b_noncommute)
    (conjugateQuotientMap nativeHomeomorph.symm.toMeasurableEquiv)
    (conjugateQuotientMap_preserving nativeHomeomorph.symm.toMeasurableEquiv μ)
    (conjugateQuotientMap_horizontal nativeHomeomorph.symm.toMeasurableEquiv
      nativeHomeomorph_symm_physical)
    originalCentralCylinder originalCentralCylinder_measurable
  intro x y hy
  rw [← conjugateCylinder_eq_original]
  change nativeHomeomorph.symm (nativeHomeomorph (quotientMap (x, y))) ∈
    centralQuotientCylinder ↔ x ∈ centralD
  rw [nativeHomeomorph.symm_apply_apply]
  exact diagonalCylinder_select centralD centralD_deckSet_disjoint x y hy

/-- Failure of pure discrete spectrum for the original legal rectangle hull's
literal R² translations on actual complex L². -/
theorem original_translation_not_pure_discrete
    (μ : Measure X) [IsProbabilityMeasure μ] [VAddInvariantMeasure ℝ X μ]
    (hunique : UniqueFlowProbability μ) :
    ¬ Dense (Submodule.span ℂ (CharacterEigenvectors (H := Plane)
      (originalMeasure μ)) : Set (L2C (originalMeasure μ))) := by
  intro hdense
  apply original_central_indicator_not_mem_character_closure μ hunique
  rw [hdense.closure_eq]
  trivial

end Pisot79.Native

#print axioms Pisot79.Native.original_central_indicator_not_mem_character_closure
#print axioms Pisot79.Native.original_translation_not_pure_discrete

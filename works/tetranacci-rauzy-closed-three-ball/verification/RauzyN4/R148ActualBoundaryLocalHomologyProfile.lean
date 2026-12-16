import RauzyN4.R148ActualBoundaryLocalH2Closed
import RauzyN4.R148ActualBoundaryLocalLower
import RauzyN4.R148QZNeighborhoodHighVanishing

/-! The complete actual integral local homology profile of the boundary.

The objects are the unchanged singular chain complexes and the actual
singleton-complement relative quotient.  The degree-two coordinate is the
already proved localization of the same global class.  These homology
statements do not assert a surface atlas or a boundary homeomorphism.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace RauzyN4.R148ActualBoundaryLocalHomologyProfile
open BoundaryPunctureExhaustion R148BoundaryAbsoluteHomology
open R148ActualBoundaryLocalH2 R148ActualBoundaryLocalH2Closed
open R148ActualBoundaryLocalLower R148ActualPunctureH1 R148ActualPunctureH2
open R148QZNeighborhoodHighVanishing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- All positive degrees of the actual deleted-point singular homology
vanish, including integral torsion. -/
theorem actualPuncturePositiveHomology_isZero (p : BoundarySpace)
    (n : ℕ) (hn : 0 < n) :
    IsZero (IntegerHomology.homology (TopCat.of (puncture p)) n) := by
  by_cases h1 : n = 1
  · subst n
    exact actualPunctureH1_isZero p
  by_cases h2 : n = 2
  · subst n
    exact actualPunctureH2_isZero p
  exact actualPunctureHigh_isZero p n (by omega)

/-- The degree-zero reduced group and all positive degrees refer to the
actual whole puncture, with no member-sector hypothesis. -/
theorem actualPunctureIntegralAcyclic (p : BoundarySpace) :
    IsZero (IntegerHomology.reducedZero (TopCat.of (puncture p))) ∧
      ∀ n : ℕ, 0 < n →
        IsZero (IntegerHomology.homology (TopCat.of (puncture p)) n) :=
  ⟨actualPunctureReducedH0_isZero p, actualPuncturePositiveHomology_isZero p⟩

/-- Each non-top degree of genuine singleton-complement local homology
vanishes. In higher degrees this is the actual pair long exact sequence. -/
theorem actualBoundaryLocalHomology_isZero_of_ne_two
    (p : BoundarySpace) (n : ℕ) (hn : n ≠ 2) :
    IsZero (BoundaryLocalHomology p n) := by
  by_cases h0 : n = 0
  · subst n
    exact actualBoundaryLocalH0_isZero p
  by_cases h1 : n = 1
  · subst n
    exact actualBoundaryLocalH1_isZero p
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  letI : Epi (boundaryLocalizationMap p (k + 1)) :=
    localizationMap_epi (TopCat.of BoundarySpace) (puncture p) k
      (actualPuncturePositiveHomology_isZero p k (by omega))
  exact IsZero.of_epi (boundaryLocalizationMap p (k + 1))
    (boundaryIntegerHomologyIsZeroOfPositiveNeTwo (k + 1) (by omega) hn)

/-- Complete local integral homology, with the original relative type
exposed. This is a homology statement, not a recognition theorem. -/
theorem actualBoundaryIntegralLocalHomologyProfile (p : BoundarySpace) :
    Nonempty (IntegerHomology.relativeHomology (TopCat.of BoundarySpace)
      ({p}ᶜ : Set BoundarySpace) 2 ≃ₗ[ℤ] ℤ) ∧
    ∀ n : ℕ, n ≠ 2 →
      IsZero (IntegerHomology.relativeHomology (TopCat.of BoundarySpace)
        ({p}ᶜ : Set BoundarySpace) n) :=
  ⟨⟨actualBoundarySingletonComplementH2Equiv p⟩,
    actualBoundaryLocalHomology_isZero_of_ne_two p⟩

/-- One global integral coordinate, localized through the actual quotient,
provides the same chosen generator at every boundary point. -/
theorem actualBoundaryLocalGenerator_uniform (p : BoundarySpace) :
    actualBoundaryLocalH2Equiv p
      (boundaryLocalizationMap p 2 (boundaryIntegerH2Equiv.symm 1)) = 1 := by
  rw [actualBoundaryLocalH2Equiv_localization, LinearEquiv.apply_symm_apply]

end RauzyN4.R148ActualBoundaryLocalHomologyProfile

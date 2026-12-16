import RauzyN4.OriginalRootLocalHomology
import RauzyN4.SingularLowDegreeSequence

/-! Low-degree INTEGER local homology on every unchanged original root.
H0 of the actual puncture pair is zero. H1 is the actual reduced H0 of
the puncture. No connectivity of the puncture, disk or manifold is assumed. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace RauzyN4.OriginalIntegralHomology
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- A fully discharged degree-zero result, for all twelve roots and all points. -/
theorem original_local_H0_zero (r : Fin 12) (x : rootContact r) :
    IsZero (rootLocalHomology r x 0) := by
  letI := OriginalExtensor.original_roots_contractible r
  letI : Nonempty (puncturedRoot r x) :=
    (original_punctured_root_nonempty r x).to_subtype
  exact IntegerHomology.relative_zero_isZero (rootSpace r) (puncturedRoot r x)

/-- The previously missing n=0 endpoint uses REDUCED zero homology. -/
def original_local_H1_iso_reduced_puncture (r : Fin 12) (x : rootContact r) :
    rootLocalHomology r x 1 ≅
      IntegerHomology.reducedZero (TopCat.of (puncturedRoot r x)) := by
  letI := OriginalExtensor.original_roots_contractible r
  exact IntegerHomology.relativeOneReducedIso (rootSpace r) (puncturedRoot r x)

/-- The actual puncture inclusion surjects onto H0 of the full original root. -/
theorem original_puncture_H0_inclusion_epi (r : Fin 12) (x : rootContact r) :
    Epi (IntegerHomology.homologyMap
      (IntegerHomology.inclusion (rootSpace r) (puncturedRoot r x)) 0) := by
  letI := OriginalExtensor.original_roots_contractible r
  letI : Nonempty (puncturedRoot r x) :=
    (original_punctured_root_nonempty r x).to_subtype
  exact IntegerHomology.inclusion_H0_epi (rootSpace r) (puncturedRoot r x)

/-- The isomorphism retains the actual local connecting homomorphism. -/
theorem original_local_H1_reduced_hom (r : Fin 12) (x : rootContact r) :
    (original_local_H1_iso_reduced_puncture r x).hom ≫
      kernel.ι (IntegerHomology.pointAugmentation (TopCat.of (puncturedRoot r x))) =
      IntegerHomology.connecting (rootSpace r) (puncturedRoot r x) 0 := by
  letI := OriginalExtensor.original_roots_contractible r
  exact IntegerHomology.relativeOneReducedIso_hom_ι _ _

/-- The ACTUAL local H1 -> punctured H0 -> Z sequence on a root. -/
def original_local_low_sequence (r : Fin 12) (x : rootContact r) :
    ShortComplex (ModuleCat.{0} ℤ) := by
  letI := OriginalExtensor.original_roots_contractible r
  exact IntegerHomology.lowSequence (rootSpace r) (puncturedRoot r x)

theorem original_local_low_sequence_shortExact (r : Fin 12) (x : rootContact r) :
    (original_local_low_sequence r x).ShortExact := by
  letI := OriginalExtensor.original_roots_contractible r
  letI : Nonempty (puncturedRoot r x) :=
    (original_punctured_root_nonempty r x).to_subtype
  exact IntegerHomology.lowSequence_shortExact _ _

/-- Existence of the section is discharged using the proved nonempty puncture. -/
def original_local_low_sequence_splitting (r : Fin 12) (x : rootContact r) :
    (original_local_low_sequence r x).Splitting := by
  letI := OriginalExtensor.original_roots_contractible r
  letI : Nonempty (puncturedRoot r x) :=
    (original_punctured_root_nonempty r x).to_subtype
  exact IntegerHomology.lowSequenceSplitting _ _ (Classical.arbitrary _)

/-- An unconditional actual integer-module direct sum for every original point. -/
def original_puncture_H0_split (r : Fin 12) (x : rootContact r) :
    puncturedRootHomology r x 0 ≅ rootLocalHomology r x 1 ⊞ IntegerHomology.coefficients :=
  IntegerHomology.splittingBiprodIso (original_local_low_sequence_splitting r x)

end RauzyN4.OriginalIntegralHomology

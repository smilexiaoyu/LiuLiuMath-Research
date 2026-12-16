import RauzyN4.OriginalRootStrongContraction
import RauzyN4.IntegralSingularContraction

/-! Absolute INTEGER singular homology of the twelve unchanged original roots.
This does not compute punctured or local homology and is not disk recognition. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace RauzyN4.OriginalIntegralHomology

abbrev rootSpace (r : Fin 12) : TopCat := TopCat.of (rootContact r)
abbrev rootHomology (r : Fin 12) (n : ℕ) : ModuleCat ℤ :=
  (IntegralSingular.homology n).obj (rootSpace r)

/-- No contractibility hypothesis remains on the original object. -/
def original_root_point_iso (r : Fin 12) (n : ℕ) :
    rootHomology r n ≅ (IntegralSingular.homology n).obj (TopCat.of Unit) := by
  letI := OriginalExtensor.original_roots_contractible r
  exact IntegralSingular.contractiblePointIso (rootContact r) n

/-- The zeroth group is the integer module, not zero. -/
def original_root_H0_iso_integer (r : Fin 12) :
    rootHomology r 0 ≅ ModuleCat.of ℤ ℤ := by
  letI := OriginalExtensor.original_roots_contractible r
  exact IntegralSingular.contractibleZeroIso (rootContact r)

/-- All positive integral singular homology groups of each full root vanish. -/
theorem original_root_positive_homology_zero (r : Fin 12) (n : ℕ) (hn : n ≠ 0) :
    IsZero (rootHomology r n) := by
  letI := OriginalExtensor.original_roots_contractible r
  exact IntegralSingular.contractible_positive_isZero (rootContact r) n hn

end RauzyN4.OriginalIntegralHomology

import RauzyN4.R148BoundaryAbsoluteHomology
import RauzyN4.R148InjectiveHomologyDual

/-! Actual Q/Z singular cohomology of the whole original boundary.
The input is the accepted boundary homotopy sphere and its integral homology
calculation. These are whole-boundary statements, with no puncture or compact
Alexander assertion. The degree-two coordinate retains the actual integral
generator and the injective-coefficient UCT. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace RauzyN4.R148BoundaryQZCohomology
open R148Reference R148BoundaryAbsoluteHomology
open R148InjectiveCogenerator R148InjectiveHomologyDual
set_option autoImplicit false
set_option Elab.async false

abbrev BoundaryCohomology (n : ℕ) :=
  qzSingularCohomology (TopCat.of BoundarySpace) n

/-- Vanishing is transported through the actual injective-coefficient UCT. -/
theorem boundaryPositiveCohomologyIsZero (n : ℕ) (hn : 0 < n) (hn2 : n ≠ 2) :
    IsZero (BoundaryCohomology n) :=
  (qzSingularCohomology_isZero_iff (TopCat.of BoundarySpace) n).mpr
    (boundaryIntegerHomologyIsZeroOfPositiveNeTwo n hn hn2)

theorem boundaryH1IsZero : IsZero (BoundaryCohomology 1) :=
  boundaryPositiveCohomologyIsZero 1 (by omega) (by omega)

/-- The top-degree coordinate evaluates the genuine UCT character at the
integral orientation class selected by the boundary-to-sphere equivalence. -/
def boundaryH2Equiv : BoundaryCohomology 2 ≃ₗ[ℤ] QZ :=
  (qzSingularUCT (TopCat.of BoundarySpace) 2).trans
    ((boundaryIntegerH2Equiv.arrowCongr (LinearEquiv.refl ℤ QZ)).trans
      (LinearMap.ringLmapEquivSelf ℤ ℤ QZ))

@[simp] theorem boundaryH2Equiv_apply (a : BoundaryCohomology 2) :
    boundaryH2Equiv a =
      qzSingularUCT (TopCat.of BoundarySpace) 2 a (boundaryIntegerH2Equiv.symm 1) := by
  simp only [boundaryH2Equiv, LinearEquiv.trans_apply,
    LinearMap.ringLmapEquivSelf_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply]

/-- The character coordinate is natural for every actual map into the boundary. -/
theorem boundaryH2_pullback_evaluation {Y : TopCat.{0}}
    (f : Y ⟶ TopCat.of BoundarySpace) (a : BoundaryCohomology 2)
    (c : IntegerHomology.homology Y 2) :
    qzSingularUCT Y 2 (qzSingularCohomologyMap 2 f a) c =
      qzSingularUCT (TopCat.of BoundarySpace) 2 a (IntegerHomology.homologyMap f 2 c) := by
  exact LinearMap.congr_fun (qzSingularUCT_naturality f 2 a) c

end RauzyN4.R148BoundaryQZCohomology

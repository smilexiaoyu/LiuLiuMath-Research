import RauzyN4.R148ActualPunctureH1
import RauzyN4.R148ActualPunctureH2
import RauzyN4.R148ActualBoundaryLocalH2

/-!
Close actual integral local H2 using the now unconditional two adjacent
puncture vanishing theorems. The isomorphism is the original quotient-induced
localization. Every local generator is the image of the same specified
global boundary generator. No surface-recognition or local-contractibility
hypothesis is added.
-/

noncomputable section
open Set CategoryTheory CategoryTheory.Limits

namespace RauzyN4.R148ActualBoundaryLocalH2Closed

open BoundaryPunctureExhaustion R148BoundaryAbsoluteHomology
open R148ActualBoundaryLocalH2 R148ActualPunctureH1 R148ActualPunctureH2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Invertibility of the actual quotient-induced localization, with both
adjacent puncture vanishing hypotheses now proved. -/
theorem actualBoundaryLocalizationH2_isIso (p : BoundarySpace) :
    IsIso (boundaryLocalizationMap p 2) :=
  localizationMap_isIso (TopCat.of BoundarySpace) (puncture p) 1
    (actualPunctureH2_isZero p) (actualPunctureH1_isZero p)

/-- This isomorphism's forward arrow remains the original chain-quotient map. -/
def actualBoundaryLocalH2Localization (p : BoundarySpace) :
    BoundaryIntegerHomology 2 ≅ BoundaryLocalHomology p 2 :=
  boundaryLocalH2Localization p (actualPunctureH1_isZero p) (actualPunctureH2_isZero p)

@[simp] theorem actualBoundaryLocalH2Localization_hom (p : BoundarySpace) :
    (actualBoundaryLocalH2Localization p).hom = boundaryLocalizationMap p 2 := rfl

/-- The actual singleton-complement local homology is infinite cyclic. -/
def actualBoundaryLocalH2Equiv (p : BoundarySpace) :
    BoundaryLocalHomology p 2 ≃ₗ[ℤ] ℤ :=
  boundaryLocalH2Equiv p (actualPunctureH1_isZero p) (actualPunctureH2_isZero p)

/-- The same endpoint with its full genuine relative homology type exposed. -/
def actualBoundarySingletonComplementH2Equiv (p : BoundarySpace) :
    IntegerHomology.relativeHomology (TopCat.of BoundarySpace)
      ({p}ᶜ : Set BoundarySpace) 2 ≃ₗ[ℤ] ℤ :=
  actualBoundaryLocalH2Equiv p

/-- Local coordinates preserve the accepted global integer coordinate
under the actual localization map. -/
@[simp] theorem actualBoundaryLocalH2Equiv_localization
    (p : BoundarySpace) (a : BoundaryIntegerHomology 2) :
    actualBoundaryLocalH2Equiv p (boundaryLocalizationMap p 2 a) =
      boundaryIntegerH2Equiv a :=
  boundaryLocalH2Equiv_localization p
    (actualPunctureH1_isZero p) (actualPunctureH2_isZero p) a

/-- The same global generator has coordinate one at every actual point. -/
@[simp] theorem actualBoundaryLocalH2Equiv_class (p : BoundarySpace) :
    actualBoundaryLocalH2Equiv p (boundaryLocalH2Class p) = 1 :=
  boundaryLocalH2Equiv_class p (actualPunctureH1_isZero p) (actualPunctureH2_isZero p)

theorem actualBoundaryLocalH2Class_eq_symm_one (p : BoundarySpace) :
    boundaryLocalH2Class p = (actualBoundaryLocalH2Equiv p).symm 1 :=
  boundaryLocalH2Class_eq_symm_one p
    (actualPunctureH1_isZero p) (actualPunctureH2_isZero p)

theorem actualBoundaryLocalH2Class_ne_zero (p : BoundarySpace) :
    boundaryLocalH2Class p ≠ 0 :=
  boundaryLocalH2Class_ne_zero p (actualPunctureH1_isZero p) (actualPunctureH2_isZero p)

/-- Localization through any smaller subspace uses the genuine map of
pairs and gives the same specified local generator. -/
theorem actualBoundaryLocalH2Class_from_pair
    (p : BoundarySpace) (A : Set BoundarySpace) (hA : A ⊆ puncture p) :
    IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of BoundarySpace)) hA 2
      (localizationMap (TopCat.of BoundarySpace) A 2 (boundaryIntegerH2Equiv.symm 1)) =
        boundaryLocalH2Class p :=
  boundaryLocalH2Class_from_pair p A hA

end RauzyN4.R148ActualBoundaryLocalH2Closed

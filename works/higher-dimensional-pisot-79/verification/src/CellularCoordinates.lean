/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The four verified cellular coordinates are exactly horizontal A,B and
vertical A,B letter weights.  These coordinates feed the natural Čech maps;
no choice of an isomorphism merely from equality of dimensions is used.
-/
import FiniteCohomology
import S3Rule

noncomputable section
set_option autoImplicit false

namespace Pisot79.CellularBridge

open Pisot79.Rule Pisot79.Rule.Letter Pisot79.Finite Matrix

abbrev LetterWeights := Letter → ℚ

def countPairEquiv : CountCochain ≃ₗ[ℚ] LetterWeights × LetterWeights where
  toFun c := (fun | A => c 0 | B => c 1, fun | A => c 2 | B => c 3)
  invFun w := ![w.1 A, w.1 B, w.2 A, w.2 B]
  left_inv c := by funext i; fin_cases i <;> rfl
  right_inv w := by
    apply Prod.ext <;> funext i <;> cases i <;> rfl
  map_add' c d := by
    apply Prod.ext <;> funext i <;> cases i <;> rfl
  map_smul' r c := by
    apply Prod.ext <;> funext i <;> cases i <;> rfl

/-- A cellular representative with weights constant on each oriented letter
edge, independent of its S3 vertex. -/
def weightedClosed (w : LetterWeights × LetterWeights) : closed :=
  ⟨C *ᵥ countPairEquiv.symm w, count_closed _⟩

theorem coordinates_weightedClosed (w : LetterWeights × LetterWeights) :
    coordinates (weightedClosed w) = countPairEquiv.symm w := by
  change P1 *ᵥ (C *ᵥ countPairEquiv.symm w) = countPairEquiv.symm w
  rw [mulVec_mulVec, coefficient_retraction, one_mulVec]

/-- The natural four coordinates on the verified finite cellular H1. -/
def cellularWeightsEquiv : CellularH1 ≃ₗ[ℚ] LetterWeights × LetterWeights :=
  cellularH1Equiv.trans countPairEquiv

/-- The kernel rewrite in the frozen finite-complex equivalence preserves
the quotient representative. -/
private def quotientCoordinates (K : Submodule ℚ closed)
    (h : LinearMap.ker coordinates = K) :
    (closed ⧸ K) ≃ₗ[ℚ] CountCochain := by
  rw [← h]
  exact LinearMap.quotKerEquivOfSurjective coordinates coordinates_surjective

private theorem quotientCoordinates_mk (K : Submodule ℚ closed)
    (h : LinearMap.ker coordinates = K) (z : closed) :
    quotientCoordinates K h (K.mkQ z) = coordinates z := by
  subst K
  rfl

theorem cellularH1Equiv_mk (z : closed) :
    cellularH1Equiv (exactClasses.mkQ z) = coordinates z := by
  change quotientCoordinates exactClasses coordinates_kernel
    (exactClasses.mkQ z) = coordinates z
  exact quotientCoordinates_mk exactClasses coordinates_kernel z

theorem cellularWeightsEquiv_weightedClosed (w : LetterWeights × LetterWeights) :
    cellularWeightsEquiv (exactClasses.mkQ (weightedClosed w)) = w := by
  change countPairEquiv (cellularH1Equiv (exactClasses.mkQ (weightedClosed w))) = w
  rw [cellularH1Equiv_mk, coordinates_weightedClosed]
  exact countPairEquiv.apply_symm_apply w

#print axioms countPairEquiv
#print axioms coordinates_weightedClosed
#print axioms cellularWeightsEquiv
#print axioms cellularWeightsEquiv_weightedClosed

end Pisot79.CellularBridge

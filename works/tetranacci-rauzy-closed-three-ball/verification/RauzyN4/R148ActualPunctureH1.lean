import RauzyN4.R148QZCapBasis
import RauzyN4.R148ActualPunctureCapCriterion

/-! Close the actual puncture H₁ through genuine compact-support cap duality.
This is the global R148 alternative; no deleted-member acyclicity or
full-intersection vanishing is assumed.  Surface recognition remains separate. -/
noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148ActualPunctureH1
open BoundaryPunctureExhaustion R148QZCompactSupportCap R148QZCapBasis
open R148ActualSphereSides R148ActualComplementMayerVietoris R148ActualPunctureCapCriterion
set_option autoImplicit false
set_option Elab.async false

theorem sphereOpenCap_bijective (U : Set SphereThree) (hU : IsOpen U) :
    Function.Bijective (sphereOpenCap U hU) := by
  apply capProperty_charted_open (E := EuclideanSpace ℝ (Fin 3)) (by simp) U hU
    2 1 (by simp) (sphereOpenIntegerFamily U hU)
  intro p
  exact integerFamilyOfVendor_localGenerator (TopCat.of U) 3
    (Classical.choose (R148AmbientOrientation.sphereThree_open_compactOrientation U hU)) p

/-- Integer singular H₁ of the actual boundary with an arbitrary point removed
vanishes.  Every intermediate bonding map is induced by actual inclusion. -/
theorem actualPunctureH1_isZero (p : BoundarySpace) :
    IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1) :=
  punctureH1_isZero_of_actual_caps p (sphereOpenCap_bijective omega omega_isOpen).surjective
    (fun n => (sphereOpenCap_bijective (actualWSet p n) (actualWIsOpen p n)).injective)

end RauzyN4.R148ActualPunctureH1

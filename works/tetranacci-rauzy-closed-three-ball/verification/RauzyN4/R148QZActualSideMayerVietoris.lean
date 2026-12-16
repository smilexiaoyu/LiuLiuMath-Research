import RauzyN4.R148QZMVSideGluing
import RauzyN4.R148ActualComplementSideHomology

/-! Actual complement H1 pro-zero from the proved same-side reduced-H0 maps.

The literal intersection and omega decompositions and their actual continuous
map squares are supplied by the geometric modules. The Mayer--Vietoris image
is first restricted to the actual first-side H0 kernel, then transported to
separate side-reduced coordinates. Thus the cross-side augmentation class is
never incorrectly declared pro-zero.

The sole remaining homological input in the final theorem is actual Q/Z H1
vanishing of the literal omega complement. It is retained explicitly for the
later global-duality argument.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open DifferentialGeometry.Topology

namespace RauzyN4.R148QZActualSideMayerVietoris

open R148QZReducedH0 R148QZMVSideGluing
open R148ActualSphereSides
open R148ActualComplementMayerVietoris
open R148ActualComplementSideDecomposition R148ActualComplementSideHomology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- The correct sidewise hypothesis kills the actual complement H1 bonding
map. No zero map on the full intersection reduced H0 is required. -/
theorem actualWQZH1_map_eq_zero_of_sidewise_zero
    (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m)
    (hω : IsZero (homology (TopCat.of (omega : Set SphereThree)) 1))
    (hside : ∀ i : Bool, reducedZeroMap (intersectionSideMap (p := p) hnm i) = 0) :
    homologyMap (actualWInclusion (p := p) hnm) 1 = 0 := by
  apply qzH1Map_eq_zero_of_side_coordinates
    (actualWInclusion (p := p) hnm)
    (actualWInclusion_mapsTo_omega (p := p) hnm)
    (actualWInclusion_mapsTo_window (p := p) hnm)
    (omegaInW_isOpen p m) (windowInW_isOpen p m) (actualW_cover p m)
    (omegaInW_isOpen p n) (windowInW_isOpen p n) (actualW_cover p n)
    (A := fun i : Bool => TopCat.of (intersectionSide p m i))
    (B := fun i : Bool => TopCat.of (intersectionSide p n i))
    (Ω := fun i : Bool => TopCat.of (omegaSide p m i))
    (TopCat.isoOfHomeo (intersectionSigmaHomeomorph p m))
    (TopCat.isoOfHomeo (intersectionSigmaHomeomorph p n))
    (TopCat.isoOfHomeo (omegaSigmaHomeomorph p m))
    (intersectionSideMap (p := p) hnm) (qSide p m)
  · exact intersectionSigmaHomeomorph_bonding_square (p := p) hnm
  · exact (qSigma_intersection_square p m).symm
  · exact hside
  · exact omegaInWQZH1zero_of_ambient p n hω
  · exact windowInWQZH1zero p n

/-- The accepted same-side M0 consequences supply the degree-zero input.
Only actual Q/Z H1(omega)=0 remains for the global-duality stage. -/
theorem actualWQZH1_proZero_of_omegaH1zero
    (p : BoundarySpace)
    (hω : IsZero (homology (TopCat.of (omega : Set SphereThree)) 1)) :
    ∀ n : ℕ, ∃ m : ℕ, ∃ hnm : n ≤ m,
      homologyMap (actualWInclusion (p := p) hnm) 1 = 0 := by
  intro n
  obtain ⟨m, hnm, hside⟩ := intersectionSide_reducedZero_proZero p n
  exact ⟨m, hnm, actualWQZH1_map_eq_zero_of_sidewise_zero p hnm hω hside⟩

end RauzyN4.R148QZActualSideMayerVietoris

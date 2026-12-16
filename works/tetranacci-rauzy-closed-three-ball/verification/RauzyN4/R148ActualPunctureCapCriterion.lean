import RauzyN4.R148ActualSphereBoundaryCompactSupport
import RauzyN4.R148QZActualSideMayerVietoris

/-! Exact remaining cap hypotheses for the original puncture H₁ theorem.
The two-sided degree-zero input is already proved for the actual members.
No full-intersection vanishing or ANR of closed truncations is assumed. -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148ActualPunctureCapCriterion
open BoundaryPunctureExhaustion R148ActualSphereCompactification R148ActualSphereSides
open R148ActualComplementMayerVietoris R148QZActualSideMayerVietoris
open R148NeighborhoodAmbientTransport R148PunctureNeighborhoodCohomology
open R148SphereNeighborhoodCompactCohomology R148SphereNeighborhoodCompactNaturality
open R148SphereNeighborhoodColimitNaturality R148ActualSphereBoundaryCompactSupport
open R148QZCompactSupport R148QZCompactSupportOpenNaturality R148QZCompactSupportCap
open R148QZSphereCapNaturality
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

def actualWIsOpen (p : BoundarySpace) (n : ℕ) : IsOpen (actualWSet p n) :=
  (sphereClosedStage_isClosed p n).isOpen_compl

/-- Duality is used only through injectivity of the actual target cap map. -/
theorem sphereClosedNeighborhoodMap_eq_zero_of_actualH1Map_eq_zero
    (p : BoundarySpace) {n m : ℕ} (hnm : n ≤ m)
    (hcap : Function.Injective (sphereOpenCap (actualWSet p n) (actualWIsOpen p n)))
    (hh : R148QZReducedH0.homologyMap (actualWInclusion (p := p) hnm) 1 = 0) :
    sphereClosedNeighborhoodMap (p := p) hnm 1 = 0 := by
  apply LinearMap.ext
  intro z
  let en := neighborhoodCompactEquiv (sphereClosedStage p n) (sphereClosedStage_isClosed p n)
  let em := neighborhoodCompactEquiv (sphereClosedStage p m) (sphereClosedStage_isClosed p m)
  have hsub : actualWSet p m ⊆ actualWSet p n :=
    complementSubset (sphereClosedStage_mono (p := p) hnm)
  have hnat := neighborhoodCompactEquiv_naturality (sphereClosedStage_isClosed p n)
    (sphereClosedStage_isClosed p m) (sphereClosedStage_mono (p := p) hnm) z
  have hc := sphereOpenCap_natural_apply (actualWSet p m) (actualWSet p n)
    (actualWIsOpen p m) (actualWIsOpen p n) hsub (em z)
  change R148QZReducedH0.homologyMap (actualWInclusion (p := p) hnm) 1
      (sphereOpenCap (actualWSet p m) (actualWIsOpen p m) (em z)) =
    sphereOpenCap (actualWSet p n) (actualWIsOpen p n)
      (extensionBetween (TopCat.of SphereThree) (actualWIsOpen p m) (actualWIsOpen p n) hsub 2 (em z)) at hc
  have hz : R148QZReducedH0.homologyMap (actualWInclusion (p := p) hnm) 1
      (sphereOpenCap (actualWSet p m) (actualWIsOpen p m) (em z)) = 0 := by
    rw [hh]
    rfl
  have hext : extensionBetween (TopCat.of SphereThree) (actualWIsOpen p m)
      (actualWIsOpen p n) hsub 2 (em z) = 0 := by
    apply hcap
    rw [map_zero]
    exact hc.symm.trans hz
  change sphereClosedNeighborhoodMap (p := p) hnm 1 z = 0
  apply en.injective
  rw [map_zero]
  exact hnat.trans hext

/-- The genuine actual omega cap surjectivity and actual stage cap injectivity
are sufficient to close the original integer singular puncture H₁. -/
theorem punctureH1_isZero_of_actual_caps (p : BoundarySpace)
    (hωcap : Function.Surjective (sphereOpenCap omega omega_isOpen))
    (hcap : ∀ n, Function.Injective (sphereOpenCap (actualWSet p n) (actualWIsOpen p n))) :
    IsZero (IntegerHomology.homology (TopCat.of (puncture p)) 1) := by
  apply h1_isZero_of_eventualSphereClosedNeighborhoodZero p
  intro n
  obtain ⟨m, hnm, hz⟩ :=
    actualWQZH1_proZero_of_omegaH1zero p (omegaH1IsZero_of_cap_surjective hωcap) n
  exact ⟨m, hnm, sphereClosedNeighborhoodMap_eq_zero_of_actualH1Map_eq_zero p hnm (hcap n) hz⟩

end RauzyN4.R148ActualPunctureCapCriterion

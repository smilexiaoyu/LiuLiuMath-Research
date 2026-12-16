import RauzyN4.ActualComplementWindows

/-! No ball or tameness
claim about either Rauzy side is used: only a convex Euclidean open ball. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.StandardBallExteriorCohomology
open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification
open R148IntegerNeighborhoodCohomology R148SphereNeighborhoodCompactCohomology
open R148IntegerSphereBoundaryNeighborhood IntegralComplementRestriction
open ActualComplementWindows
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The exterior of the charted ordinary ball includes the actual point at infinity. -/
def exterior (p : Space3) (r : ℝ) : Set SphereThree :=
  (Set.image sphereChart (Metric.ball p r))ᶜ

theorem exterior_closed (p : Space3) (r : ℝ) : IsClosed (exterior p r) :=
  (sphereChart_openEmbedding.isOpenMap _ Metric.isOpen_ball).isClosed_compl

def ballComplementEquiv (p : Space3) (r : ℝ) :
    ↥(Metric.ball p r) ≃ₜ ↥((exterior p r)ᶜ) :=
  (sphereChart_openEmbedding.isEmbedding.homeomorphImage (Metric.ball p r)).trans
    (Homeomorph.setCongr (compl_compl (Set.image sphereChart (Metric.ball p r)))).symm

theorem ballComplementEquiv_val (p : Space3) (r : ℝ) (x : Metric.ball p r) :
    (ballComplementEquiv p r x).val = sphereChart x.val := rfl

/-- All-neighborhood integer H¹, not singular H¹ of a possibly wild compactum. -/
theorem exterior_neighborhood_h1 (p : Space3) (r : ℝ) (hr : 0 < r) :
    Subsingleton (NeighborhoodCohomology (subsetEmbedding (exterior p r)) 1) := by
  letI : ContractibleSpace ↥(Metric.ball p r) :=
    (convex_ball p r).contractibleSpace ⟨p,Metric.mem_ball_self hr⟩
  letI : ContractibleSpace ↥((exterior p r)ᶜ) :=
    (ballComplementEquiv p r).symm.contractibleSpace
  letI : Subsingleton (integralSingularHomology 1 ↥((exterior p r)ᶜ)) :=
    integralSingularHomology_subsingleton_of_contractible 1 (by decide) _
  exact (IntegralComplementDegreeOneCertified.complementEquiv
    (exterior p r) (exterior_closed p r)).injective.subsingleton

theorem exterior_restriction_zero (p : Space3) (r : ℝ) (hr : 0 < r)
    (K : Set SphereThree) (hK : K ⊆ exterior p r) : restrict hK 1 = 0 := by
  letI := exterior_neighborhood_h1 p r hr
  apply LinearMap.ext
  intro z
  change IntegralComplementRestriction.restrict hK 1 z = 0
  rw [Subsingleton.elim z 0, map_zero]

/-- Reuses the actual original boundary comparison, with the same original embedding. -/
theorem original_boundary_neighborhood_h1 :
    Subsingleton (NeighborhoodCohomology (subsetEmbedding actualSphereBoundary) 1) := by
  letI : Subsingleton (BoundaryCohomology 1) :=
    boundaryPositiveCohomology_subsingleton 1 (by decide) (by decide)
  exact (actualSphereBoundaryComparisonEquiv 1).injective.subsingleton

end RauzyN4.StandardBallExteriorCohomology

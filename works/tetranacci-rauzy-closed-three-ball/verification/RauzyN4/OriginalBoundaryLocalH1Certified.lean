import RauzyN4.ClosedCoverNeighborhoodH1
import RauzyN4.OriginalCompactifiedObstacle

/-! Unconditional original local integer homology and SAME local-kernel
perfection. The radius is selected before all classes and both sides.
No terminal compactification, product end, or disk filling is asserted. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalBoundaryLocalH1Certified
open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification
open R148IntegerNeighborhoodCohomology R148SphereNeighborhoodCompactCohomology
open ActualComplementWindows IntegralComplementRestriction ActualWindowDualityGoal
open StandardBallExteriorCohomology SameKernelHomotopyGoal SameKernelCommutatorGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- Transport through the proved union equality, retaining both literal
inclusions; the closed compactum itself is not assumed to be an ANR. -/
theorem closed_cover_detection_of_eq (S E A : Set SphereThree)
    (hSA : S ⊆ A) (hEA : E ⊆ A) (hUnion : S ∪ E = A)
    (hS : IsClosed S) (hE : IsClosed E) (hSE : IsPathConnected (S ∩ E))
    (z : NeighborhoodCohomology (subsetEmbedding A) 1)
    (hzS : IntegralComplementRestriction.restrict hSA 1 z = 0)
    (hzE : IntegralComplementRestriction.restrict hEA 1 z = 0) : z = 0 := by
  subst A
  exact ClosedCoverNeighborhoodH1.closed_cover_detection S E hS hE hSE z hzS hzE

/-- Produces the previously frozen closed-cover vanishing input. -/
theorem original_boundary_neighborhood_restriction : OriginalBoundaryNeighborhoodRestriction := by
  intro p hp s hs
  obtain ⟨r,hr,hrs,E,hE,hconn,hUnion,hEr⟩ :=
    OriginalCompactifiedObstacle.original_obstacle p hp s hs
  refine ⟨r,hr,hrs,?_⟩
  apply LinearMap.ext
  intro z
  change IntegralComplementRestriction.restrict (removed_mono p hrs) 1 z = 0
  have hSs : actualSphereBoundary ⊆ removed p s := by
    rw [removed_cover]
    exact subset_union_left
  have hEs : E ⊆ removed p s := by
    rw [← hUnion]
    exact subset_union_right
  apply closed_cover_detection_of_eq actualSphereBoundary E (removed p s)
    hSs hEs hUnion actualSphereBoundary_isClosed hE hconn
  · letI := original_boundary_neighborhood_h1
    exact Subsingleton.elim _ _
  · have hFr : exterior p r ⊆ removed p r := by
      rw [removed_cover]
      exact subset_union_right
    have hcomp :
        IntegralComplementRestriction.restrict hEs 1
          (IntegralComplementRestriction.restrict (removed_mono p hrs) 1 z) =
        IntegralComplementRestriction.restrict hEr 1
          (IntegralComplementRestriction.restrict hFr 1 z) := by
      change ((IntegralComplementRestriction.restrict hEs 1).comp
        (IntegralComplementRestriction.restrict (removed_mono p hrs) 1)) z =
        ((IntegralComplementRestriction.restrict hEr 1).comp
          (IntegralComplementRestriction.restrict hFr 1)) z
      rw [restrict_comp,restrict_comp]
    rw [hcomp]
    letI := exterior_neighborhood_h1 p r hr
    rw [Subsingleton.elim (IntegralComplementRestriction.restrict hFr 1 z) 0,map_zero]

/-- The ORIGINAL total small-ball complement map vanishes; the radius is
uniform over every original integer cycle and all its components. -/
theorem original_window_h1 (p : Space3) (hp : p ∈ euclideanBoundary)
    (s : ℝ) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∃ hrs : r ≤ s,
      integralSingularHomologyMap 1 (windowInclusion p hrs) = 0 := by
  obtain ⟨r,hr,hrs,hkill⟩ := original_boundary_neighborhood_restriction p hp s hs
  exact ⟨r,hr,hrs,(OriginalLocalDualityCertified.original_window_goal p r s hrs).mpr hkill⟩

/-- One radius works simultaneously for BOTH complete actual open sides. -/
theorem original_both_sides_uniform_h1 (p : Space3) (hp : p ∈ euclideanBoundary)
    (s : ℝ) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∃ hrs : r ≤ s, ∀ inside : Bool,
      integralSingularHomologyMap 1
        (LocalIntegerKernelGoal.ballInclusion (openSide inside) p hrs) = 0 := by
  obtain ⟨r,hr,hrs,hkill⟩ := original_window_h1 p hp s hs
  exact ⟨r,hr,hrs,OriginalLocalDualityCertified.original_side_goal p r s hrs hkill⟩

theorem original_boundary_integer_h1 : BoundaryIntegerKernelGoal.OriginalBoundaryIntegerH1 :=
  OriginalLocalDualityCertified.original_boundary_restriction_suffices
    original_boundary_neighborhood_restriction

/-- No local-H1 or replacement producer is now supplied by the caller. -/
theorem both_sides_same_kernel_perfection :
    ∀ (inside : Bool) (O : Set Space3), IsOpen O → ∀ a : ↥(openSide inside ∩ O),
      (commutator (localKernel inside O a)).map (localKernel inside O a).subtype =
        localKernel inside O a :=
  OriginalLocalDualityCertified.both_sides_kernel_perfection_of_boundary_restriction
    original_boundary_neighborhood_restriction

/-- Perfection is a property of that exact kernel itself. -/
theorem same_local_kernel_commutator_top (inside : Bool) (O : Set Space3)
    (hO : IsOpen O) (a : ↥(openSide inside ∩ O)) :
    commutator (localKernel inside O a) = ⊤ := by
  apply top_unique
  intro g hg
  have hm : (g : FundamentalGroup ↥(openSide inside ∩ O) a) ∈
      (commutator (localKernel inside O a)).map
      (localKernel inside O a).subtype := by
    rw [both_sides_same_kernel_perfection inside O hO a]
    exact g.property
  obtain ⟨k,hk,hkg⟩ := hm
  have heq : k = g := Subtype.ext hkg
  exact heq ▸ hk

theorem original_boundary_sphere_retained : Goals.RelativeBoundarySphere :=
  R148BoundarySphereGluing.relative_boundary_sphere

theorem original_frozen_goal : ActualWindowDualityGoal.OriginalBoundaryNeighborhoodRestriction :=
  original_boundary_neighborhood_restriction

end RauzyN4.OriginalBoundaryLocalH1Certified

import RauzyN4.FrozenBoundaryIntegerKernelGoal
import RauzyN4.LocalIntegerKernelReductionCertified

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.BoundaryIntegerKernelCertified
open R148ActualEuclideanBoundarySphere R148ActualClosedSideANE
open SameKernelHomotopyGoal SameKernelCommutatorGoal LocalIntegerKernelGoal
open BoundaryIntegerKernelGoal LocalIntegerKernelReductionCertified
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Interior points need no additional homological theorem: the actual
source side ball IS a convex ball in the original Euclidean coordinates. -/
theorem local_integerH1_of_open (U : Set Space3) (hU : IsOpen U)
    (p : Space3) (hp : p ∈ U) : LocalIntegerH1At U p := by
  intro s hs
  obtain ⟨t,ht,htU⟩ := Metric.isOpen_iff.mp hU p hp
  let r := min t s
  have hr : 0 < r := lt_min ht hs
  have hrU : Metric.ball p r ⊆ U := (Metric.ball_subset_ball (min_le_left t s)).trans htU
  have he : U ∩ Metric.ball p r = Metric.ball p r := inter_eq_right.mpr hrU
  have hc : Convex ℝ (U ∩ Metric.ball p r) := by rw [he]; exact convex_ball p r
  letI : ContractibleSpace ↥(U ∩ Metric.ball p r) :=
    hc.contractibleSpace ⟨p,hp,Metric.mem_ball_self hr⟩
  letI : Subsingleton (integralSingularHomology 1 ↥(U ∩ Metric.ball p r)) :=
    integralSingularHomology_subsingleton_of_contractible 1 (by decide) _
  refine ⟨r,hr,min_le_right t s,?_⟩
  ext z
  change integralSingularHomologyMap 1 (ballInclusion U p (min_le_right t s)) z = 0
  rw [Subsingleton.elim z 0, map_zero]

theorem openSide_isOpen (inside : Bool) : IsOpen (openSide inside) := by
  cases inside
  · exact euclideanOutside_isOpen
  · exact euclideanInside_isOpen

theorem closedSide_interior (inside : Bool) : interior (closedSide inside) = openSide inside := by
  cases inside
  · exact closureOutside_interior
  · exact euclideanInside_eq_interior.symm

theorem closedSide_frontier (inside : Bool) : frontier (closedSide inside) = euclideanBoundary := by
  cases inside
  · exact closureOutside_frontier
  · exact euclideanBoundary_eq_frontier.symm

theorem original_interior_integerH1 (inside : Bool) (p : Space3)
    (hp : p ∈ openSide inside) : LocalIntegerH1At (openSide inside) p :=
  local_integerH1_of_open _ (openSide_isOpen inside) p hp

/-- The only remaining centers are the actual boundary points. -/
theorem all_closedSide_centers_from_boundary (inside : Bool)
    (hb : ∀ p ∈ euclideanBoundary, LocalIntegerH1At (openSide inside) p) :
    ∀ p ∈ closedSide inside, LocalIntegerH1At (openSide inside) p := by
  intro p hp
  by_cases hi : p ∈ openSide inside
  · exact original_interior_integerH1 inside p hi
  · have hnot : p ∉ interior (closedSide inside) := by rwa [closedSide_interior]
    have hf : p ∈ frontier (closedSide inside) := ⟨subset_closure hp,hnot⟩
    exact hb p ((closedSide_frontier inside) ▸ hf)

/-- CONDITIONAL original-kernel perfection, with the hypothesis restricted
to the literal original boundary. No local integer H1 hypothesis is hidden. -/
theorem original_frozen_goal : BoundaryIntegerH1SufficesGoal := by
  intro inside hb
  exact perfection_of_local_integer_homology inside
    (all_closedSide_centers_from_boundary inside hb)

theorem both_sides_perfection_of_boundary_H1 (h : OriginalBoundaryIntegerH1) :
    ∀ (inside : Bool) (O : Set Space3), IsOpen O →
      ∀ a : ↥(openSide inside ∩ O),
        (commutator (localKernel inside O a)).map (localKernel inside O a).subtype =
          localKernel inside O a :=
  fun inside => original_frozen_goal inside (h inside)

theorem original_boundary_sphere_retained : Goals.RelativeBoundarySphere :=
  R148BoundarySphereGluing.relative_boundary_sphere

end RauzyN4.BoundaryIntegerKernelCertified

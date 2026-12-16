import RauzyN4.FrozenOriginalBallDetectionGoal
import RauzyN4.UniformOriginalOpenSideFilling

/-! Actual two-sided, all-points, all-representations nonabelian local
vanishing. No completion, end, residual-solvability of an original group,
or open-side disk-filling hypothesis is an input. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.UniformOriginalBallDetection
open EndImageFillingGoal OriginalBallDetectionGoal OriginalKernelImageDetection
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
open UniformOriginalOpenSideFilling
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem original_frozen_goal : UniformOriginalBallDetectionGoal := by
  intro p hp epsilon hepsilon
  let V : Set Space3 := Metric.ball p epsilon
  let pfalse : ↥(closedSide false ∩ V) :=
    ⟨p,boundary_mem_closedSide false p hp,Metric.mem_ball_self hepsilon⟩
  let ptrue : ↥(closedSide true ∩ V) :=
    ⟨p,boundary_mem_closedSide true p hp,Metric.mem_ball_self hepsilon⟩
  obtain ⟨rfalse,hfalse,killfalse⟩ :=
    uniform_small_source_detection false V Metric.isOpen_ball pfalse
  obtain ⟨rtrue,htrue,killtrue⟩ :=
    uniform_small_source_detection true V Metric.isOpen_ball ptrue
  let delta : ℝ := min epsilon (min rfalse rtrue)
  have hd : 0 < delta := lt_min hepsilon (lt_min hfalse htrue)
  have hde : delta ≤ epsilon := min_le_left _ _
  have hdfalse : delta ≤ rfalse :=
    (min_le_right epsilon _).trans (min_le_left rfalse rtrue)
  have hdtrue : delta ≤ rtrue :=
    (min_le_right epsilon _).trans (min_le_right rfalse rtrue)
  refine ⟨delta,hd,hde,?_⟩
  intro inside a G _ hG chi
  cases inside with
  | false =>
    apply killfalse ↥(openSide false ∩ Metric.ball p delta)
      (sideInclusion false (Metric.ball_subset_ball hde)) _ a G hG chi
    intro z
    exact (Metric.mem_ball.mp z.property.2).trans_le hdfalse
  | true =>
    apply killtrue ↥(openSide true ∩ Metric.ball p delta)
      (sideInclusion true (Metric.ball_subset_ball hde)) _ a G hG chi
    intro z
    exact (Metric.mem_ball.mp z.property.2).trans_le hdtrue

/-- The single delta also precedes the solvable group, its derived length,
its cardinality, and the choice of any representation into it. -/
theorem original_both_sides_uniform_solvable_detection
    (p : Space3) (hp : p ∈ euclideanBoundary)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ hde : delta ≤ epsilon,
      ∀ (inside : Bool) (a : ↥(openSide inside ∩ Metric.ball p delta))
        (G : Type) [Group G] [Group.IsSolvable G]
        (chi : FundamentalGroup ↥(openSide inside ∩ Metric.ball p epsilon)
          (sideInclusion inside (Metric.ball_subset_ball hde) a) →* G),
        chi.comp (FundamentalGroup.map
          (sideInclusion inside (Metric.ball_subset_ball hde)) a) = 1 := by
  obtain ⟨delta,hd,hde,hkill⟩ := original_frozen_goal p hp epsilon hepsilon
  refine ⟨delta,hd,hde,?_⟩
  intro inside a G _ _ chi
  exact hkill inside a G (noPerfectSubgroups_of_solvable G) chi

end RauzyN4.UniformOriginalBallDetection

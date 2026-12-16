import RauzyN4.FrozenUniformBoundaryFillingGoal
import RauzyN4.OriginalM1TwoObligations

/-! Compactness supplies one radius before every boundary point, both sides
and every original parameterized circle. Neither missing input is hidden. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.UniformOriginalBoundaryFilling
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal EndImageFillingGoal
open UniformBoundaryFillingGoal OriginalM1TwoObligationsGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem original_frozen_goal : FrozenUniformBoundaryFillingGoal := by
  classical
  intro hm epsilon hepsilon
  have he : 0 < epsilon / 2 := half_pos hepsilon
  have hloc (q : ↥euclideanBoundary) :
      ∃ d : ℝ, 0 < d ∧ d ≤ epsilon / 2 ∧
        ∀ inside : Bool, ∀ f : C(PathDisk.Sphere,Space3),
          range f ⊆ openSide inside ∩ Metric.ball q.val d →
          ∃ F : C(PathDisk.Disk,Space3),
            F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
            range F ⊆ openSide inside ∩ Metric.ball q.val (epsilon / 2) := by
    obtain ⟨a,ha,hae,haf⟩ := hm false q.val q.property (epsilon / 2) he
    obtain ⟨b,hb,hbe,hbf⟩ := hm true q.val q.property (epsilon / 2) he
    refine ⟨min a b,lt_min ha hb,(min_le_left a b).trans hae,?_⟩
    intro inside f hf
    cases inside with
    | false => exact haf f (hf.trans (inter_subset_inter_right _
        (Metric.ball_subset_ball (min_le_left a b))))
    | true => exact hbf f (hf.trans (inter_subset_inter_right _
        (Metric.ball_subset_ball (min_le_right a b))))
  choose d hd hde hfill using hloc
  have hcover : euclideanBoundary ⊆ ⋃ q : ↥euclideanBoundary,
      Metric.ball q.val (d q / 2) := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,Metric.mem_ball_self (half_pos (hd ⟨p,hp⟩))⟩
  obtain ⟨r,hr,hLeb⟩ := lebesgue_number_lemma_of_metric
    euclideanBoundary_isCompact (fun q : ↥euclideanBoundary =>
      (Metric.isOpen_ball : IsOpen (Metric.ball q.val (d q / 2)))) hcover
  refine ⟨min r epsilon,lt_min hr hepsilon,min_le_right _ _,?_⟩
  intro inside p hp f hf
  obtain ⟨q,hq⟩ := hLeb p hp
  have hpq : dist p q.val < d q / 2 :=
    Metric.mem_ball.mp (hq (Metric.mem_ball_self hr))
  have hfq : range f ⊆ openSide inside ∩ Metric.ball q.val (d q) := by
    intro z hz
    have h := hf hz
    refine ⟨h.1,?_⟩
    exact Metric.ball_subset_ball (half_le_self (hd q).le)
      (hq (Metric.ball_subset_ball (min_le_left r epsilon) h.2))
  obtain ⟨F,htrace,hF⟩ := hfill q inside f hfq
  refine ⟨F,htrace,?_⟩
  intro z hz
  have h := hF hz
  refine ⟨h.1,Metric.mem_ball.mpr ?_⟩
  have hzq : dist z q.val < epsilon / 2 := Metric.mem_ball.mp h.2
  have hqp : dist q.val p < d q / 2 := by rwa [dist_comm]
  have htri := dist_triangle z q.val p
  have hbound := hde q
  linarith

/-- All original boundary points and both sides share the produced radius;
TerminalCompletion and the closed-surface group principle remain explicit. -/
theorem original_uniform_filling_of_two_obligations
    (ht : CapTreeCompletion.TerminalCompletion) (hs : ClosedSurfaceGroupPrinciple) :
    UniformOriginalBoundaryFilling :=
  original_frozen_goal (OriginalM1TwoObligations.original_frozen_goal ht hs)

end RauzyN4.UniformOriginalBoundaryFilling

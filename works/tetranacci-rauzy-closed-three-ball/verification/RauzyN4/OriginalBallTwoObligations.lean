import RauzyN4.OriginalBallSide
import RauzyN4.ActualClosedSurfaceGroupCertified

/-! Final exact dependency reduction. The ball-side identification is paid.
The two genuinely UNPAID geometric inputs remain explicit arguments:
TerminalCompletion and the general Bing ambient sphere straightening.
This file is not an unconditional proof of either original ball goal. -/
noncomputable section
open Set Topology Metric
open scoped ContinuousMap
namespace RauzyN4.OriginalBallTwoObligations
open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification
open SameKernelHomotopyGoal GlobalComplementULCGoal OriginalBallSide
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Exact circle-to-disk filling clause, including diameter control and
the original uniform quantifier order. No cross-side path condition. -/
def ComplementSmallCircleFilling (S:Set Space3) : Prop :=
  ∀epsilon:ℝ,0<epsilon → ∃delta:ℝ,0<delta ∧ delta≤epsilon ∧
    ∀f:C(PathDisk.Sphere,Space3),range f⊆Sᶜ → Metric.diam (range f)<delta →
      ∃F:C(PathDisk.Disk,Space3),
        F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall)=f ∧
        range F⊆Sᶜ ∧ Metric.diam (range F)<epsilon

/-- A remaining general theorem, stated as a proposition NOT an axiom.
Its conclusion must supply an actual ambient homeomorphism, not merely
an abstract sphere homeomorphism, homotopy equivalence or PL approximation. -/
def BingSphereStraightening : Prop :=
  ∀f:C(StandardSphere,Space3),IsClosedEmbedding f →
    ComplementSmallCircleFilling (range f) →
      ∃h:Space3≃ₜSpace3,h '' range f=sphere (0:Space3) 1

theorem actual_original_filling_input (h:OriginalComplementOneULC) :
    ComplementSmallCircleFilling (range boundaryEmbedding) := by
  unfold ComplementSmallCircleFilling
  rw [boundaryEmbedding_range]
  exact h

theorem original_boundary_standardization_of_bing
    (hB:BingSphereStraightening) (hU:OriginalComplementOneULC) :
    BoundaryStandardization := by
  obtain ⟨h,hh⟩:=hB boundaryEmbedding boundaryEmbedding_isClosedEmbedding
    (actual_original_filling_input hU)
  refine ⟨planeEuclideanHomeomorph.trans h,?_⟩
  rw [boundaryEmbedding_range] at hh
  change h '' (planeEuclideanHomeomorph '' frontier (planeTranslate 0))=sphere (0:Space3) 1 at hh
  change (h ∘ planeEuclideanHomeomorph) '' frontier (planeTranslate 0)=sphere (0:Space3) 1
  exact (Set.image_image h planeEuclideanHomeomorph (frontier (planeTranslate 0))).symm.trans hh

/-- Closed surface classification and the original kernel/image argument
are consumed from the accepted proof. They are NOT extra assumptions. -/
theorem original_ball_goals_of_two_geometric_obligations
    (hT:CapTreeCompletion.TerminalCompletion) (hB:BingSphereStraightening) :
    Goals.AmbientThreeBall ∧ Goals.ClosedThreeBall := by
  have hU:=ActualClosedSurfaceGroups.original_global_filling_of_terminal_completion hT
  have hbd:=original_boundary_standardization_of_bing hB hU
  exact ⟨ambient_ball_iff_boundary_standardization.mpr hbd,
    original_closed_ball_goal_of_boundary_standardization hbd⟩

/-- Stronger witness form: the exact original body, boundary, interior and
exterior are all standardized by ONE original ambient map. -/
theorem original_pair_witness_of_two_geometric_obligations
    (hT:CapTreeCompletion.TerminalCompletion) (hB:BingSphereStraightening) :
    ∃h:stablePlane≃ₜSpace3,
      h '' planeTranslate 0=closedBall (0:Space3) 1 ∧
      h '' frontier (planeTranslate 0)=sphere (0:Space3) 1 ∧
      h '' interior (planeTranslate 0)=ball (0:Space3) 1 ∧
      h '' (planeTranslate 0)ᶜ=(closedBall (0:Space3) 1)ᶜ := by
  obtain ⟨h,hbd⟩:=original_boundary_standardization_of_bing hB
    (ActualClosedSurfaceGroups.original_global_filling_of_terminal_completion hT)
  exact ⟨h,same_map_original_body h hbd,hbd,same_map_original_interior h hbd,
    same_map_original_exterior h hbd⟩

end RauzyN4.OriginalBallTwoObligations

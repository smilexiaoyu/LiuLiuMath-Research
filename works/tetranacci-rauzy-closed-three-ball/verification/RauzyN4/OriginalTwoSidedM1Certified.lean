import RauzyN4.OriginalCompletionLocalFactorization
import RauzyN4.UniformOriginalOpenSideFilling

/-!
Exact disk filling in both original open sides, with no geometric premise.

The local proof is the final geometry-to-filling step of
UniformOriginalOpenSideFilling.lean, now fed by the actual local
factorization theorem. Compactness then supplies one boundary radius
before every point, both sides, and every parameterized circle.

The target formulas are written out, rather than referring to an old
unproved goal proposition.
-/
noncomputable section
open Set Topology
open scoped ContinuousMap

namespace RauzyN4.OriginalTwoSidedM1Certified

open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal EndImageFillingGoal
open UniformOriginalOpenSideFilling

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- Unconditional local M1 on the original boundary and the original sides.
The entire prescribed circle parameter is the disk's exact boundary. -/
theorem original_two_sided_m1 :
    ∀ (inside : Bool) (p : Space3), p ∈ euclideanBoundary →
      ∀ epsilon : ℝ, 0 < epsilon →
        ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
          ∀ f : C(PathDisk.Sphere, Space3),
            range f ⊆ openSide inside ∩ Metric.ball p delta →
            ∃ F : C(PathDisk.Disk, Space3),
              F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
              range F ⊆ openSide inside ∩ Metric.ball p epsilon := by
  intro inside p hp epsilon hepsilon
  obtain ⟨V,hV,hpV,hVO,hfactor⟩ :=
    OriginalCompletionLocalFactorization.original_local_factorizations
      inside p hp epsilon hepsilon
  let pV : ↥(closedSide inside ∩ V) :=
    ⟨p,boundary_mem_closedSide inside p hp,hpV⟩
  obtain ⟨delta,hd,hfill⟩ := uniform_open_filling_of_factorization
    inside V (Metric.ball p epsilon) hV hVO hfactor pV
  refine ⟨min delta epsilon, lt_min hd hepsilon, min_le_right _ _, ?_⟩
  intro f hsmall
  apply hfill f
  exact hsmall.trans (inter_subset_inter_right (openSide inside)
    (Metric.ball_subset_ball (min_le_left delta epsilon)))

/-- Compactness of the actual original boundary gives one radius before
all boundary centers, both sides, and all continuous circle maps. -/
theorem uniform_original_boundary_filling :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
        ∀ (inside : Bool) (p : Space3), p ∈ euclideanBoundary →
          ∀ f : C(PathDisk.Sphere, Space3),
            range f ⊆ openSide inside ∩ Metric.ball p delta →
            ∃ F : C(PathDisk.Disk, Space3),
              F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
              range F ⊆ openSide inside ∩ Metric.ball p epsilon := by
  classical
  intro epsilon hepsilon
  have he : 0 < epsilon / 2 := half_pos hepsilon
  have hloc (q : ↥euclideanBoundary) :
      ∃ d : ℝ, 0 < d ∧ d ≤ epsilon / 2 ∧
        ∀ inside : Bool, ∀ f : C(PathDisk.Sphere,Space3),
          range f ⊆ openSide inside ∩ Metric.ball q.val d →
          ∃ F : C(PathDisk.Disk,Space3),
            F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
            range F ⊆ openSide inside ∩ Metric.ball q.val (epsilon / 2) := by
    obtain ⟨a,ha,hae,haf⟩ :=
      original_two_sided_m1 false q.val q.property (epsilon / 2) he
    obtain ⟨b,hb,hbe,hbf⟩ :=
      original_two_sided_m1 true q.val q.property (epsilon / 2) he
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

end RauzyN4.OriginalTwoSidedM1Certified

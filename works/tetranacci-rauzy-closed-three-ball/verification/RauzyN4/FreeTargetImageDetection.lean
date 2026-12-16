import RauzyN4.FrozenFreeTargetGoal
import RauzyN4.UniformOriginalBallDetection

/-! The free-target case includes arbitrary rank. Nielsen-Schreier is
actually consumed; no finite-generation hypothesis on a subgroup is used. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.FreeTargetImageDetection
open EndImageFillingGoal OriginalKernelImageDetection
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem noPerfectSubgroups_of_free (G : Type*) [Group G] [IsFreeGroup G] :
    NoPerfectSubgroups G := by
  intro H hH
  have hp : commutator H = ⊤ := subgroup_perfect H hH
  have hempty : IsEmpty (IsFreeGroup.Generators H) := ⟨fun i => by
    let chi : H →* Multiplicative ℤ :=
      IsFreeGroup.lift (fun _ : IsFreeGroup.Generators H => Multiplicative.ofAdd (1 : ℤ))
    have hz : chi = 1 := perfect_hom_eq_one hp
      (noPerfectSubgroups_of_solvable (Multiplicative ℤ)) chi
    have he : chi (IsFreeGroup.of i) = 1 :=
      congrArg (fun f : H →* Multiplicative ℤ => f (IsFreeGroup.of i)) hz
    have hv : chi (IsFreeGroup.of i) = Multiplicative.ofAdd (1 : ℤ) :=
      IsFreeGroup.lift_of _ i
    have hbad : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) = 1 := hv.symm.trans he
    have hb : (1 : ℤ) = 0 := congrArg (fun z : Multiplicative ℤ => Multiplicative.toAdd z) hbad
    exact (one_ne_zero : (1 : ℤ) ≠ 0) hb⟩
  letI := hempty
  apply le_antisymm _ bot_le
  intro g hg
  change g = 1
  have he : (⟨g,hg⟩ : H) = 1 :=
    (IsFreeGroup.toFreeGroup H).injective (Subsingleton.elim _ _)
  exact congrArg (fun x : H => (x : G)) he

theorem original_free_target_goal : FreeTargetGoal.FrozenFreeTargetGoal :=
  fun G _ _ => noPerfectSubgroups_of_free G

/-- Actual complete original ball intersections, at one common two-side radius. -/
theorem original_both_sides_uniform_free_detection
    (p : Space3) (hp : p ∈ euclideanBoundary)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ hde : delta ≤ epsilon,
      ∀ (inside : Bool) (a : ↥(openSide inside ∩ Metric.ball p delta))
        (G : Type) [Group G] [IsFreeGroup G]
        (chi : FundamentalGroup ↥(openSide inside ∩ Metric.ball p epsilon)
          (sideInclusion inside (Metric.ball_subset_ball hde) a) →* G),
        chi.comp (FundamentalGroup.map
          (sideInclusion inside (Metric.ball_subset_ball hde)) a) = 1 := by
  obtain ⟨delta,hd,hde,hkill⟩ :=
    UniformOriginalBallDetection.original_frozen_goal p hp epsilon hepsilon
  refine ⟨delta,hd,hde,?_⟩
  intro inside a G _ _ chi
  exact hkill inside a G (noPerfectSubgroups_of_free G) chi

end RauzyN4.FreeTargetImageDetection

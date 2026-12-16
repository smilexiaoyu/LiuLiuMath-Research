import RauzyN4.FrozenProductEndImageGoal
import RauzyN4.UniformOriginalOpenSideFilling

/-! The corrected local factorization obligation is EXACT for the original
M1 target: it is neither whole-kernel triviality nor a stronger free-source
independence requirement. Necessity uses literal continuous disk extensions. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalLocalFactorizationCriterion
open EndImageFillingGoal OriginalKernelImageDetection UniformOriginalOpenSideFilling
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

/-- All circle extensions make the literal induced based map trivial. -/
theorem induced_map_zero_of_all_circle_extensions
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (j : C(X,Y))
    (hfill : ∀ f : C(PathDisk.Sphere,X), ∃ F : C(PathDisk.Disk,Y),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = j.comp f)
    (x : X) : FundamentalGroup.map j x = 1 := by
  ext g
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨F,hF⟩ := hfill (PathDisk.boundaryLoop p)
  have hn : (j.comp (PathDisk.boundaryLoop p)).Nullhomotopic :=
    nullhomotopic_of_exists_continuous_closedBall (E := ℂ)
      (by norm_num : (0 : ℝ) ≤ 1) ⟨F,hF⟩
  have he : (j.comp (PathDisk.boundaryLoop p)).comp
      (PathDisk.circleParameter.symm : C(loopCircle,PathDisk.Sphere)) =
      pathToCircle (p.map j.continuous) := by
    ext t
    change j (pathToCircle p
      (PathDisk.circleParameter (PathDisk.circleParameter.symm t))) = _
    rw [PathDisk.circleParameter.apply_symm_apply, pathToCircle_natural]
    rfl
  have hnloop : (pathToCircle (p.map j.continuous)).Nullhomotopic := by
    rw [← he]
    exact hn.comp_left _
  exact Path.Homotopic.Quotient.eq.mpr
    ((pathToCircle_nullhomotopic_iff (p.map j.continuous)).mp hnloop)

/-- The reverse direction uses the TRIVIAL target group. No additional
compactification or group-theoretic independence condition is necessary. -/
theorem local_factorizations_of_original_M1
    (hm : OriginalTwoSidedM1) : LocalGoodFactorizations := by
  intro inside p hp epsilon hepsilon
  obtain ⟨delta,hd,hde,hfill⟩ := hm inside p hp epsilon hepsilon
  let V : Set Space3 := Metric.ball p delta
  let hVO : V ⊆ Metric.ball p epsilon := Metric.ball_subset_ball hde
  refine ⟨V,Metric.isOpen_ball,Metric.mem_ball_self hd,hVO,?_⟩
  intro a
  let j := sideInclusion inside hVO
  have hzero : FundamentalGroup.map j a = 1 := by
    apply induced_map_zero_of_all_circle_extensions
    intro f
    let ambient : C(PathDisk.Sphere,Space3) :=
      (⟨Subtype.val,continuous_subtype_val⟩ :
        C(↥(openSide inside ∩ V),Space3)).comp f
    have ha : Set.range ambient ⊆ openSide inside ∩ Metric.ball p delta := by
      rintro y ⟨z,rfl⟩
      exact (f z).property
    obtain ⟨F,htrace,hF⟩ := hfill ambient ha
    let target : C(PathDisk.Disk,↥(openSide inside ∩ Metric.ball p epsilon)) :=
      ⟨fun z => ⟨F z,hF ⟨z,rfl⟩⟩, F.continuous.subtype_mk _⟩
    refine ⟨target,?_⟩
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun q : C(PathDisk.Sphere,Space3) => q z) htrace
  refine ⟨PUnit, inferInstance, noPerfectSubgroups_of_solvable PUnit,
    (1 : FundamentalGroup ↥(openSide inside ∩ V) a →* PUnit),
    (1 : PUnit →* FundamentalGroup ↥(openSide inside ∩ Metric.ball p epsilon) (j a)), ?_⟩
  rw [hzero]
  rfl

/-- This exact equivalence does not assert that either side has been proved
unconditionally for the original embedding. -/
theorem original_frozen_goal :
    ProductEndImageGoal.FrozenLocalFactorizationEquivalenceGoal :=
  ⟨original_M1_of_local_factorizations, local_factorizations_of_original_M1⟩

end RauzyN4.OriginalLocalFactorizationCriterion

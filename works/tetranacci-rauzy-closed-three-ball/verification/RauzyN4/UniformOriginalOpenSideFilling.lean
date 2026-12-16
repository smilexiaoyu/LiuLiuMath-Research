import RauzyN4.OriginalKernelImageDetection

/-! From annihilation of the original local-kernel IMAGE to actual open-side
closed-disk extensions. The radius precedes all circles. No source kernel
is replaced, and the whole prescribed circle parameter is preserved. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.UniformOriginalOpenSideFilling
open EndImageFillingGoal OriginalKernelImageDetection
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

/-- Conversion uses the literal sphere parameter, not only a loop class. -/
theorem exact_disk_after_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(PathDisk.Sphere, X)) (j : C(X,Y))
    (hz : FundamentalGroup.map j (f (PathDisk.boundaryPoint 0))
      (Path.Homotopic.Quotient.mk (ControlledCircle.spherePath f)) = 1) :
    ∃ F : C(PathDisk.Disk,Y),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = j.comp f := by
  have hp : ((ControlledCircle.spherePath f).map j.continuous).Homotopic
      (Path.refl (j (f (PathDisk.boundaryPoint 0)))) :=
    Path.Homotopic.Quotient.eq.mp hz
  have hnat : (ControlledCircle.spherePath f).map j.continuous =
      ControlledCircle.spherePath (j.comp f) := by
    apply Path.ext
    funext t
    rfl
  obtain ⟨F, hF⟩ := PathDisk.exists_disk hp
  refine ⟨F, hF.trans ?_⟩
  rw [hnat, ControlledCircle.boundary_of_spherePath]

/-- A genuine geometry-to-filling bridge. Only the actual kernel image-zero
certificate remains input; small closed-side nullhomotopies are produced. -/
theorem uniform_original_open_filling : UniformOpenSideFillingGoal := by
  intro inside V O hV hVO hkill p
  obtain ⟨eta, heta, hball⟩ := Metric.isOpen_iff.mp hV p.val p.property.2
  obtain ⟨r, hr, hsmall⟩ :=
    OriginalSmallSourceKernel.original_small_source_kernel inside V hV p
  let delta : ℝ := min eta r
  refine ⟨delta, lt_min heta hr, ?_⟩
  intro f hf
  have hnear (z : PathDisk.Sphere) : dist (f z) p.val < delta :=
    Metric.mem_ball.mp (hf ⟨z,rfl⟩).2
  have hfV (z : PathDisk.Sphere) : f z ∈ openSide inside ∩ V := by
    refine ⟨(hf ⟨z,rfl⟩).1, hball ?_⟩
    exact Metric.mem_ball.mpr ((hnear z).trans_le (min_le_left eta r))
  let fV : C(PathDisk.Sphere, ↥(openSide inside ∩ V)) :=
    ⟨fun z => ⟨f z,hfV z⟩, f.continuous.subtype_mk _⟩
  have hdist : ∀ z, dist (fV z : Space3) p.val < r :=
    fun z => (hnear z).trans_le (min_le_right eta r)
  have hn := (hsmall PathDisk.Sphere fV hdist).1
  let z0 : PathDisk.Sphere := PathDisk.boundaryPoint 0
  let loop : FundamentalGroup PathDisk.Sphere z0 :=
    Path.Homotopic.Quotient.mk
      (ControlledCircle.spherePath (ContinuousMap.id PathDisk.Sphere))
  let j := sideInclusion inside hVO
  have hz : FundamentalGroup.map (j.comp fV) z0 loop = 1 := by
    rw [← map_comp_apply]
    exact hkill (fV z0)
      ⟨FundamentalGroup.map fV z0 loop,
        source_map_mem_kernel inside V fV hn z0 loop⟩
  obtain ⟨D,hD⟩ := exact_disk_after_map
    (ContinuousMap.id PathDisk.Sphere) (j.comp fV) hz
  let F : C(PathDisk.Disk,Space3) :=
    (⟨Subtype.val,continuous_subtype_val⟩ :
      C(↥(openSide inside ∩ O),Space3)).comp D
  refine ⟨F, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro z
    exact congrArg
      (fun q : C(PathDisk.Sphere,↥(openSide inside ∩ O)) => (q z : Space3)) hD
  · rintro y ⟨z,rfl⟩
    exact (D z).property

/-- A checked based factorization suffices, without an injective kernel map,
a finitely generated kernel, or a perfect finite successor. -/
theorem uniform_open_filling_of_factorization
    (inside : Bool) (V O : Set Space3) (hV : IsOpen V) (hVO : V ⊆ O)
    (hf : ActualGoodFactorization inside hVO) (p : ↥(closedSide inside ∩ V)) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ f : C(PathDisk.Sphere, Space3),
        Set.range f ⊆ openSide inside ∩ Metric.ball (p : Space3) delta →
        ∃ F : C(PathDisk.Disk, Space3),
          F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
          Set.range F ⊆ openSide inside ∩ O :=
  uniform_original_open_filling inside V O hV hVO
    (kernel_image_zero_of_factorization inside hV hVO hf) p

/-- The original boundary belongs to both complete actual closed sides. -/
theorem boundary_mem_closedSide (inside : Bool) (p : Space3)
    (hp : p ∈ euclideanBoundary) : p ∈ closedSide inside := by
  cases inside with
  | false => exact boundary_subset_closureOutside hp
  | true =>
    change p ∈ euclideanTile
    simpa only [closureInside] using boundary_subset_closureInside hp

/-- Precise final local quantifiers. The single unpaid input is explicit. -/
theorem original_M1_of_local_factorizations
    (hf : LocalGoodFactorizations) : OriginalTwoSidedM1 := by
  intro inside p hp epsilon hepsilon
  obtain ⟨V,hV,hpV,hVO,hfactor⟩ := hf inside p hp epsilon hepsilon
  let pV : ↥(closedSide inside ∩ V) :=
    ⟨p,boundary_mem_closedSide inside p hp,hpV⟩
  obtain ⟨delta,hd,hfill⟩ := uniform_open_filling_of_factorization
    inside V (Metric.ball p epsilon) hV hVO hfactor pV
  refine ⟨min delta epsilon, lt_min hd hepsilon, min_le_right _ _, ?_⟩
  intro f hsmall
  apply hfill f
  exact hsmall.trans (inter_subset_inter_right (openSide inside)
    (Metric.ball_subset_ball (min_le_left delta epsilon)))

theorem original_frozen_goal : UniformOpenSideFillingGoal :=
  uniform_original_open_filling

end RauzyN4.UniformOriginalOpenSideFilling

import RauzyN4.R148ActualNineDiskFrames

/-! The previously missing geometric retention premise for ALL NINE
complete original disk models. The same ambient ten-cell U0 is retained.
Root-interior points have an actual two-tile neighborhood; forbidden
return colours are excluded by complete all-tail root-chart certificates.
A root-disk homeomorphism alone would not prove any of these open claims. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ActualNineOpenDiskRetention
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortRootIdentifications R148ActualRecursiveOpenDiskPorts
open R148ActualFirstMacroOpenRetention R148ActualFirstMacroNineDiskTraces
open R148ActualNineDiskFrames R148RootBoundaryPunctureHomology
open R148ActualRecursiveOpenPortPieceContractions R148DiskTraceContractions
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Quantify every first colour and every excluded second colour; in
particular this includes root9, not only the older root10/root11 cases. -/
theorem all_required_zero_colour_exclusions :
    ∀ i : Fin 9, requiresZero i = true →
      ∀ a : Coloured.Colour, ∀ b : Fin 3,
        0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId (diskRoot i) a b.succ) := by decide

theorem root_avoids_excluded_colours (r : Fin 12)
    (h : ∀ a : Coloured.Colour, ∀ b : Fin 3,
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId r a b.succ))
    (x : rootContact r) : (x:R4)-latticeVec (rootAt r) ∉ nonzeroColours := by
  intro hx
  obtain ⟨b,hb⟩ := mem_iUnion.mp hx
  have hxK : (x:R4) ∈ ⋃ a : Coloured.Colour, Coloured.tile a := by
    rw [Coloured.tiles_cover]
    exact x.property.1
  obtain ⟨a,ha⟩ := mem_iUnion.mp hxK
  have hc : (x:R4) ∈ Coloured.Kernel.rootChart r a b.succ := by
    refine ⟨ha,?_⟩
    rwa [proj_on_a3 (rootAt_a3 r)]
  rw [(Coloured.Kernel.rootChart_empty_iff r a b.succ).mpr (h a b)] at hc
  exact hc.elim

/-- Actual neighborhood membership, before the macro affine transport. -/
theorem intrinsic_in_retained_neighborhood (i : Fin 9)
    (x : rootContact (diskRoot i)) (hx : x ∈ rootIntrinsicInterior (diskRoot i)) :
    rootPointPlane (diskRoot i) x ∈ interior (retainedNeighborhood i) := by
  by_cases hz : requiresZero i = true
  · rw [retainedNeighborhood,if_pos hz]
    have hc := root_avoids_excluded_colours (diskRoot i)
      (all_required_zero_colour_exclusions i hz) x
    have hp : rootPointPlane (diskRoot i) x ∈ rootZeroRegion (diskRoot i) :=
      ⟨intrinsic_root_mem_pairExclusiveRegion _ x hx,hc⟩
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((rootZeroRegion_isOpen _).mem_nhds hp) (rootZeroRegion_subset_zeroNeighbour _))
  · rw [retainedNeighborhood,if_neg hz]
    exact intrinsic_root_mem_pair_interior _ x hx

/-- No caller-provided retention flag or unknown neighborhood is present. -/
theorem all_nine_intrinsic_interiors_retained (i : Fin 9)
    (x : rootContact (diskRoot i)) (hx : x ∈ rootIntrinsicInterior (diskRoot i)) :
    diskFrame i (rootPointPlane (diskRoot i) x) ∈ firstMacroU0 := by
  have hi : diskFrame i (rootPointPlane (diskRoot i) x) ∈
      diskFrame i '' interior (retainedNeighborhood i) :=
    ⟨_,intrinsic_in_retained_neighborhood i x hx,rfl⟩
  rw [(diskFrame i).image_interior] at hi
  exact interior_mono (whole_neighborhood_image_subset i) hi

/-- The literal DZ wholeDiskMap retains the ENTIRE open model disk in the
same U0, including the unequal-depth two-disk entry. -/
theorem all_nine_model_open_disks_retained (i : Fin 9) :
    modelOpenDisk ⊆ traceDomain (wholeDiskMap i) firstMacroU0 := by
  intro u hu
  change (wholeDiskMap i u : stablePlane) ∈ firstMacroU0
  rw [wholeDiskMap_value]
  apply all_nine_intrinsic_interiors_retained
  change (rootBoundaryFaceHomeomorph (diskRoot i)
    ((boundaryFixedModel (diskRoot i)).homeomorph.symm u) : BoundarySpace) ∈
      interior (boundaryFace (diskRoot i))
  apply (boundaryFixedModel_mem_ball_iff (diskRoot i) _).mp
  have hu' : (u:ModelPlane) ∈ Metric.ball (0:ModelPlane) 1 := hu
  simpa only [Homeomorph.apply_symm_apply] using hu'

theorem mapped_open_disk_in_same_trace (i : Fin 9) :
    (fun u : ↥ModelDisk => (wholeDiskMap i u : stablePlane)) '' modelOpenDisk ⊆ diskTrace i := by
  rintro x ⟨u,hu,rfl⟩
  exact ⟨(wholeDiskMap i u).property,all_nine_model_open_disks_retained i hu⟩

end RauzyN4.R148ActualNineOpenDiskRetention

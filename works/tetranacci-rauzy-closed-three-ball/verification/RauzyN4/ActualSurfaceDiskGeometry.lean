import RauzyN4.ActualSurfaceChartDisk

/-! All of the complement is retained. Its connectedness is produced from
the actual chart and the connected surface, not added as a surgery premise. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.ActualSurfaceDiskGeometry
open SurfaceDiskGoal ActualSurfaceChartDisk
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {S : Type} [TopologicalSpace S] [T2Space S] (d : ChartDisk S)

theorem unitDisk_source : Metric.closedBall (0 : SurfaceDiskGoal.Plane) 1 ⊆ d.chart.source :=
  (Metric.closedBall_subset_closedBall (by norm_num)).trans d.margin

theorem hole_open : IsOpen (hole d) :=
  d.chart.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans (unitDisk_source d))

theorem disk_compact : IsCompact (disk d) :=
  (isCompact_closedBall (0 : SurfaceDiskGoal.Plane) 1).image_of_continuousOn
    (d.chart.continuousOn.mono (unitDisk_source d))

theorem disk_closed : IsClosed (disk d) := (disk_compact d).isClosed

theorem core_closed : IsClosed (core d) := (hole_open d).isClosed_compl

theorem hole_subset_disk : hole d ⊆ disk d := image_mono Metric.ball_subset_closedBall

theorem core_union_disk : core d ∪ disk d = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ hole d
  · exact Or.inr (hole_subset_disk d hx)
  · exact Or.inl hx

theorem closure_hole : closure (hole d) = disk d := by
  apply Subset.antisymm
  · exact closure_minimal (hole_subset_disk d) (disk_closed d)
  · rintro x ⟨v,hv,rfl⟩
    rw [mem_closure_iff]
    intro U hU hvU
    have hc : v ∈ closure (Metric.ball (0 : SurfaceDiskGoal.Plane) 1) := by
      rw [closure_ball (0 : SurfaceDiskGoal.Plane) one_ne_zero]
      exact hv
    have ho : IsOpen (d.chart.source ∩ d.chart ⁻¹' U) :=
      d.chart.isOpen_inter_preimage hU
    obtain ⟨w,hw,hwb⟩ := mem_closure_iff.mp hc _ ho ⟨unitDisk_source d hv,hvU⟩
    exact ⟨d.chart w,hw.2,⟨w,hwb,rfl⟩⟩

theorem core_inter_disk : core d ∩ disk d = rim d := by
  ext x
  constructor
  · rintro ⟨hx,⟨v,hv,rfl⟩⟩
    have hn : ¬ dist v 0 < 1 := fun hh => hx ⟨v,Metric.mem_ball.mpr hh,rfl⟩
    have he : dist v 0 = 1 := le_antisymm (Metric.mem_closedBall.mp hv) (le_of_not_gt hn)
    exact ⟨v,Metric.mem_sphere.mpr he,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    have hvd : v ∈ Metric.closedBall (0 : SurfaceDiskGoal.Plane) 1 := Metric.sphere_subset_closedBall hv
    refine ⟨?_,v,hvd,rfl⟩
    rintro ⟨w,hw,hwe⟩
    have hsw : w ∈ d.chart.source := unitDisk_source d (Metric.ball_subset_closedBall hw)
    have he := d.chart.injOn hsw (unitDisk_source d hvd) hwe
    rw [he] at hw
    have hn := Metric.mem_sphere.mp hv
    have hl := Metric.mem_ball.mp hw
    linarith

theorem frontier_hole : frontier (hole d) = rim d := by
  rw [frontier,closure_hole,(hole_open d).interior_eq]
  exact (inter_comm (disk d) (core d)).trans (core_inter_disk d)

theorem core_compact [CompactSpace S] : IsCompact (core d) :=
  (core_closed d).isCompact

theorem core_pathConnected [ChartedSpace SurfaceDiskGoal.Plane S] [PathConnectedSpace S] :
    IsPathConnected (core d) := by
  letI : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace SurfaceDiskGoal.Plane S
  apply isPathConnected_compl_image_ball d.chart _ (unitDisk_source d)
  rw [← Module.finrank_eq_rank]
  norm_num [SurfaceDiskGoal.Plane]

theorem original_frozen_goal : FrozenActualSurfaceDiskGoal := by
  intro S _ _ _ _ _ p b hpb N hN hpN
  obtain ⟨d,hp,hd⟩ := exists_centered_chart_disk p b hpb N hN hpN
  exact ⟨d,hp,hd,hole_open d,disk_compact d,core_compact d,core_pathConnected d,
    core_union_disk d,core_inter_disk d,frontier_hole d⟩

end RauzyN4.ActualSurfaceDiskGeometry

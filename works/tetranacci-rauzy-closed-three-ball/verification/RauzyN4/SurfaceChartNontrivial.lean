import RauzyN4.ActualSurfaceChartDisk

noncomputable section
open Set Topology
namespace RauzyN4.SurfaceChartNontrivial
open SurfaceDiskGoal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Even the puncture center is produced, with no extra nontriviality premise. -/
theorem exists_other_point {S : Type} [TopologicalSpace S]
    [ChartedSpace SurfaceDiskGoal.Plane S] (b : S) : ∃ p : S, p ≠ b := by
  let c := chartAt SurfaceDiskGoal.Plane b
  have hb : b ∈ c.source := mem_chart_source _ b
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp c.open_target (c b) (c.map_source hb)
  obtain ⟨v,hv⟩ := exists_norm_eq SurfaceDiskGoal.Plane (half_pos hr).le
  have htarget : c b + v ∈ c.target := by
    apply hball
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm,add_sub_cancel_left,hv]
    linarith
  refine ⟨c.symm (c b+v),?_⟩
  intro he
  have he' := congrArg c he
  rw [c.right_inv htarget] at he'
  have hz : v = 0 := add_left_cancel (he'.trans (add_zero _).symm)
  rw [hz,norm_zero] at hv
  linarith

end RauzyN4.SurfaceChartNontrivial

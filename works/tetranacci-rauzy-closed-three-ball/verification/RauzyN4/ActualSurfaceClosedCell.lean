import RauzyN4.ActualSurfaceDiskGeometry

/-! A literal closed-cell homeomorphism onto the produced disk, with exactly
its parameterized unit circle meeting the complete complement. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.ActualSurfaceClosedCell

local instance cellTopology (n : ℕ) : TopologicalSpace (ClosedCell n) := by
  unfold ClosedCell
  infer_instance
local instance cellCoe (n : ℕ) : CoeOut (ClosedCell n) (EuclideanSpace ℝ (Fin n)) :=
  ⟨fun v => v.val⟩

open SurfaceDiskGoal ActualSurfaceDiskGeometry
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {S : Type} [TopologicalSpace S] [T2Space S] (d : ChartDisk S)

theorem cell_mem_ball (v : ClosedCell 2) : (v : SurfaceDiskGoal.Plane) ∈ Metric.closedBall 0 1 := by
  change dist v.val 0 ≤ 1
  simpa only [dist_zero_right] using v.property

theorem inverse_disk_mem (y : ↥(disk d)) : ‖d.chart.symm y.val‖ ≤ 1 := by
  obtain ⟨v,hv,hvy⟩ := y.property
  rw [← hvy,d.chart.left_inv (unitDisk_source d hv)]
  simpa only [Metric.mem_closedBall,dist_zero_right] using hv

def diskHomeomorph : ClosedCell 2 ≃ₜ ↥(disk d) where
  toFun v := ⟨d.chart v,⟨v,cell_mem_ball v,rfl⟩⟩
  invFun y := ⟨d.chart.symm y.val,inverse_disk_mem d y⟩
  left_inv v := by
    apply Subtype.ext
    exact d.chart.left_inv (unitDisk_source d (cell_mem_ball v))
  right_inv y := by
    apply Subtype.ext
    obtain ⟨v,hv,hvy⟩ := y.property
    exact d.chart.right_inv (hvy ▸ d.chart.map_source (unitDisk_source d hv))
  continuous_toFun :=
    (d.chart.continuousOn.comp_continuous continuous_subtype_val
      (fun v => unitDisk_source d (cell_mem_ball v))).subtype_mk _
  continuous_invFun :=
    (d.chart.continuousOn_symm.comp_continuous continuous_subtype_val
      (by
        intro y
        obtain ⟨v,hv,hvy⟩ := y.property
        exact hvy ▸ d.chart.map_source (unitDisk_source d hv))).subtype_mk _

/-- No extra interior/exterior identification is assumed. -/
theorem disk_boundary_exact (v : ClosedCell 2) :
    (diskHomeomorph d v : S) ∈ core d ↔ ‖(v : SurfaceDiskGoal.Plane)‖ = 1 := by
  constructor
  · intro hv
    have hnot : ¬ ‖(v : SurfaceDiskGoal.Plane)‖ < 1 := by
      intro hlt
      exact hv ⟨v,by simpa only [Metric.mem_ball,dist_zero_right] using hlt,rfl⟩
    exact le_antisymm v.property (le_of_not_gt hnot)
  · intro hv
    rintro ⟨w,hw,hwe⟩
    have he := d.chart.injOn (unitDisk_source d (Metric.ball_subset_closedBall hw))
      (unitDisk_source d (cell_mem_ball v)) hwe
    rw [he] at hw
    have hlt : ‖(v : SurfaceDiskGoal.Plane)‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hw
    linarith

end RauzyN4.ActualSurfaceClosedCell

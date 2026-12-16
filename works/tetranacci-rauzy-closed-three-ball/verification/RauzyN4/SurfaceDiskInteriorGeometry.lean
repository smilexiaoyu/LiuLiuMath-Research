import RauzyN4.ActualSurfaceDiskGeometry

/-! Identify interior/frontier in the actual ambient surface topology.
The removed set is the literal interior of the produced closed disk. -/
noncomputable section
open Set Topology
namespace RauzyN4.SurfaceDiskInteriorGeometry
open SurfaceDiskGoal ActualSurfaceDiskGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {S : Type} [TopologicalSpace S] [T2Space S] (d : ChartDisk S)

theorem interior_disk : interior (disk d) = hole d := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨v,hv,hvy⟩ := interior_subset hy
    have hopen : IsOpen (d.chart.source ∩ d.chart ⁻¹' interior (disk d)) :=
      d.chart.isOpen_inter_preimage isOpen_interior
    have hsub : d.chart.source ∩ d.chart ⁻¹' interior (disk d) ⊆
        Metric.closedBall (0 : SurfaceDiskGoal.Plane) 1 := by
      intro z hz
      obtain ⟨w,hw,hwz⟩ := interior_subset hz.2
      have he := d.chart.injOn (unitDisk_source d hw) hz.1 hwz
      exact he ▸ hw
    have hvim : d.chart v ∈ interior (disk d) := by
      rw [hvy]
      exact hy
    have hvopen : v ∈ d.chart.source ∩ d.chart ⁻¹' interior (disk d) :=
      ⟨unitDisk_source d hv,hvim⟩
    have hvint : v ∈ interior (Metric.closedBall (0 : SurfaceDiskGoal.Plane) 1) :=
      interior_mono hsub (hopen.interior_eq.symm ▸ hvopen)
    rw [interior_closedBall (0 : SurfaceDiskGoal.Plane) one_ne_zero] at hvint
    exact ⟨v,hvint,hvy⟩
  · intro y hy
    exact interior_mono (hole_subset_disk d) ((hole_open d).interior_eq.symm ▸ hy)

theorem core_eq_complement_interior_disk : core d = (interior (disk d))ᶜ := by
  rw [interior_disk]
  rfl

theorem frontier_disk : frontier (disk d) = rim d := by
  rw [frontier,(disk_closed d).closure_eq,interior_disk]
  exact (inter_comm (disk d) (core d)).trans (core_inter_disk d)

theorem frontier_core : frontier (core d) = rim d := by
  change frontier ((hole d)ᶜ) = _
  rw [frontier_compl,frontier_hole]

end RauzyN4.SurfaceDiskInteriorGeometry

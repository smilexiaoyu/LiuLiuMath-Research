import RauzyN4.FrozenActualSurfaceDiskGoal

/-! Produce a genuine small chart disk inside a prescribed original surface
neighborhood and disjoint from a specified original basepoint. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.ActualSurfaceChartDisk
open SurfaceDiskGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def affinePlane (a : SurfaceDiskGoal.Plane) (r : ℝ) (hr : r ≠ 0) : SurfaceDiskGoal.Plane ≃ₜ SurfaceDiskGoal.Plane where
  toFun v := a + r • v
  invFun v := r⁻¹ • (v-a)
  left_inv v := by simp [smul_smul,hr]
  right_inv v := by simp [smul_smul,hr]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem affinePlane_zero (a : SurfaceDiskGoal.Plane) (r : ℝ) (hr : r ≠ 0) :
    affinePlane a r hr 0 = a := by simp [affinePlane]

theorem affinePlane_dist (a v : SurfaceDiskGoal.Plane) (r : ℝ) (hr : 0 < r) :
    dist (affinePlane a r hr.ne' v) a = r * ‖v‖ := by
  change dist (a+r • v) a = _
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]

/-- No disk or geometric chart is supplied by the caller. -/
theorem exists_centered_chart_disk
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace SurfaceDiskGoal.Plane S]
    (p b : S) (hpb : p ≠ b) (N : Set S) (hN : IsOpen N) (hpN : p ∈ N) :
    ∃ d : ChartDisk S, d.chart 0 = p ∧ disk d ⊆ N ∩ {b}ᶜ := by
  let c := (chartAt SurfaceDiskGoal.Plane p).restrOpen (N ∩ {b}ᶜ)
    (hN.inter isOpen_compl_singleton)
  have hpc : p ∈ c.source := ⟨mem_chart_source SurfaceDiskGoal.Plane p,hpN,hpb⟩
  obtain ⟨rho,hrho,hball⟩ := Metric.isOpen_iff.mp c.open_target (c p) (c.map_source hpc)
  let r : ℝ := rho / 4
  have hr : 0 < r := div_pos hrho (by norm_num)
  let a := affinePlane (c p) r hr.ne'
  let e := a.toOpenPartialHomeomorph.trans c.symm
  have hsource : Metric.closedBall (0 : SurfaceDiskGoal.Plane) 2 ⊆ e.source := by
    intro v hv
    refine ⟨mem_univ v,hball ?_⟩
    apply Metric.mem_ball.mpr
    have hvn : ‖v‖ ≤ 2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hv
    have hdist := affinePlane_dist (c p) v r hr
    change dist (a v) (c p) < rho
    rw [hdist]
    have hmul := mul_le_mul_of_nonneg_left hvn hr.le
    dsimp only [r] at hmul ⊢
    linarith
  let d : ChartDisk S := ⟨e,hsource⟩
  refine ⟨d,?_,?_⟩
  · change c.symm (a 0) = p
    rw [affinePlane_zero]
    exact c.left_inv hpc
  · rintro x ⟨v,hv,rfl⟩
    have hs : v ∈ e.source := hsource (Metric.closedBall_subset_closedBall (by norm_num) hv)
    change c.symm (a v) ∈ N ∩ {b}ᶜ
    exact (c.map_target hs.2).2

end RauzyN4.ActualSurfaceChartDisk

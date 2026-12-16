import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Compact regular closed sets bounded by a standard sphere. This is
not a Schoenflies theorem: an ambient boundary standardization is NOT
constructed. The bounded side is recognized by elementary topology. -/
noncomputable section
open Set Topology Filter Metric
namespace RauzyN4.CompactSphereSide
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_subset_closedBall_of_frontier_subset
    (K:Set E) (hK:IsCompact K) (r:ℝ) (hr:0≤r)
    (hfr:frontier K⊆sphere (0:E) r) : K⊆closedBall (0:E) r := by
  intro x hx
  by_contra hn
  have hxr:r<‖x‖:=lt_of_not_ge (by simpa only [mem_closedBall,dist_zero_right] using hn)
  obtain ⟨y,hy,hmax⟩:=hK.exists_isMaxOn ⟨x,hx⟩ continuous_norm.continuousOn
  have hyr:r<‖y‖:=hxr.trans_le (hmax hx)
  have hyp:0<‖y‖:=lt_of_le_of_lt hr hyr
  have hyfront:y∈frontier K:=by
    refine ⟨subset_closure hy,?_⟩
    intro hi
    have hcont : Continuous (fun t:ℝ=>t • y) := continuous_id.smul continuous_const
    have ht0:Tendsto (fun t:ℝ=>t • y) (𝓝 (1:ℝ)) (𝓝 y):=by
      simpa only [one_smul] using hcont.tendsto (1:ℝ)
    have ht:Tendsto (fun t:ℝ=>t • y) (𝓝[>] (1:ℝ)) (𝓝 y):=
      ht0.mono_left nhdsWithin_le_nhds
    have hm:∀ᶠ t:ℝ in 𝓝[>] (1:ℝ),t • y∈K:=ht (mem_interior_iff_mem_nhds.mp hi)
    have hg:∀ᶠ t:ℝ in 𝓝[>] (1:ℝ),1<t:=self_mem_nhdsWithin
    obtain ⟨t,htK,ht1⟩:=(hm.and hg).exists
    have hh : ‖t • y‖ ≤ ‖y‖ := hmax htK
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (lt_trans zero_lt_one ht1)] at hh
    nlinarith
  have he:‖y‖=r:=by simpa only [mem_sphere,dist_zero_right] using hfr hyfront
  exact (ne_of_gt hyr) he


/-- No connectedness of K or its interior is assumed. The original
regular-closed condition rules out the spurious surface-only solution. -/
theorem compact_regular_eq_closedBall
    (K:Set E) (hK:IsCompact K) (hne:K.Nonempty)
    (hreg:closure (interior K)=K) (r:ℝ) (hr:0<r)
    (hfr:frontier K⊆sphere (0:E) r) : K=closedBall (0:E) r := by
  have hb:=compact_subset_closedBall_of_frontier_subset K hK r hr.le hfr
  have hint:interior K⊆ball (0:E) r:=by
    have h:=interior_mono hb
    rwa [interior_closedBall _ hr.ne'] at h
  have hneI:(interior K).Nonempty:=closure_nonempty_iff.mp (hreg.symm ▸ hne)
  have ballInside:ball (0:E) r⊆interior K:=by
    apply Metric.isPreconnected_ball.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨z,hz⟩:=hneI
      exact ⟨z,hint hz,hz⟩
    · rintro z ⟨hzcl,hzb⟩
      by_contra hnot
      have hzfront:z∈frontier K:=⟨closure_mono interior_subset hzcl,hnot⟩
      have hnorm:‖z‖=r:=by simpa only [mem_sphere,dist_zero_right] using hfr hzfront
      have hlt:‖z‖<r:=by simpa only [mem_ball,dist_zero_right] using hzb
      exact (ne_of_lt hlt) hnorm
  rw [←hreg,subset_antisymm hint ballInside,closure_ball (0:E) hr.ne']

end RauzyN4.CompactSphereSide

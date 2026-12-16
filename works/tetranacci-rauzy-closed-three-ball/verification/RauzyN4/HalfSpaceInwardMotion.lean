import RauzyN4.FrozenCompletionInwardGoal

/-! Convex half-space motions: no differentiability or PL coordinate changes. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
namespace RauzyN4.HalfSpaceInwardMotion
open CompletionBoundaryCharts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Half3 := EuclideanHalfSpace 3

instance halfMetric : MetricSpace Half3 :=
  inferInstanceAs (MetricSpace {x : E3 // 0 ≤ x 0})

def blend (q : Half3) (a : unitInterval) (v : Half3) : Half3 :=
  ⟨(1-(a : ℝ)) • v.val + (a : ℝ) • q.val, by
    change 0 ≤ (1-(a : ℝ))*v.val 0 + (a : ℝ)*q.val 0
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr a.property.2) v.property)
      (mul_nonneg a.property.1 q.property)⟩

@[simp] theorem blend_zero (q v : Half3) : blend q 0 v = v := by
  apply Subtype.ext
  simp [blend]

theorem blend_continuous (q : Half3) :
    Continuous (fun x : unitInterval × Half3 => blend q x.1 x.2) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const)

theorem blend_positive (q : Half3) (hq : 0 < q.val 0)
    (a : unitInterval) (ha : 0 < (a : ℝ)) (v : Half3) : blend q a v ∈ halfInterior := by
  change 0 < (1-(a : ℝ))*v.val 0 + (a : ℝ)*q.val 0
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr a.property.2) v.property) (mul_pos ha hq)

theorem blend_interior (q : Half3) (hq : 0 < q.val 0)
    (a : unitInterval) (v : Half3) (hv : v ∈ halfInterior) : blend q a v ∈ halfInterior := by
  by_cases ha : 0 < (a : ℝ)
  · exact blend_positive q hq a ha v
  · have hz : a = 0 := Subtype.ext (le_antisymm (le_of_not_gt ha) a.property.1)
    simpa only [hz,blend_zero] using hv

theorem blend_mem_ball (q v center : Half3) {r : ℝ}
    (hq : q ∈ Metric.ball center r) (hv : v ∈ Metric.ball center r)
    (a : unitInterval) : blend q a v ∈ Metric.ball center r := by
  change (1-(a : ℝ)) • v.val + (a : ℝ) • q.val ∈ Metric.ball center.val r
  exact convex_ball center.val r hv hq (sub_nonneg.mpr a.property.2) a.property.1 (sub_add_cancel _ _)

theorem positive_point_in_ball (v : Half3) {r : ℝ} (hr : 0 < r) :
    ∃ q : Half3, q ∈ Metric.ball v r ∧ 0 < q.val 0 := by
  let w : E3 := v.val + (r/2) • EuclideanSpace.single 0 1
  have hw : 0 < w 0 := by
    change 0 < v.val 0 + (r/2)*1
    have h := v.property
    nlinarith
  refine ⟨⟨w,hw.le⟩,?_,hw⟩
  change dist w v.val < r
  rw [dist_eq_norm]
  have he : w-v.val = (r/2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    dsimp [w]
    abel
  rw [he,norm_smul,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
  norm_num
  linarith

end RauzyN4.HalfSpaceInwardMotion

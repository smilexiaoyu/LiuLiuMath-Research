import RauzyN4.FrozenCompletionRetractionGoal
import RauzyN4.HalfSpaceInwardMotion

/-! Normal-coordinate contraction toward the actual half-space boundary.
It fixes every boundary point; all strict-time slices preserve the interior. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
namespace RauzyN4.HalfSpaceBoundaryCollapse
open CompletionBoundaryCharts HalfSpaceInwardMotion HalfSpaceBoundaryCoordinates
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

def flatten (v : HalfSpaceInwardMotion.Half3) : HalfSpaceInwardMotion.Half3 :=
  insertNormal (dropNormal v)

@[simp] theorem flatten_zero (v : HalfSpaceInwardMotion.Half3) : (flatten v).val 0 = 0 := rfl

theorem flatten_fixed (v : HalfSpaceInwardMotion.Half3) (hv : v ∉ halfInterior) : flatten v = v :=
  insert_drop v (le_antisymm (le_of_not_gt hv) v.property)

theorem continuous_flatten : Continuous flatten :=
  continuous_insertNormal.comp continuous_dropNormal

theorem flatten_dist_le (v center : HalfSpaceInwardMotion.Half3)
    (hc : center.val 0 = 0) : dist (flatten v) center ≤ dist v center := by
  change dist (flatten v).val center.val ≤ dist v.val center.val
  rw [dist_eq_norm,dist_eq_norm]
  have hs : ‖(flatten v).val-center.val‖^2 ≤ ‖v.val-center.val‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    fin_cases i
    · change (0-center.val 0)^2 ≤ (v.val 0-center.val 0)^2
      rw [hc]
      nlinarith [sq_nonneg (v.val 0)]
    · exact le_rfl
    · exact le_rfl
  nlinarith [norm_nonneg ((flatten v).val-center.val),norm_nonneg (v.val-center.val)]

def collapse (a : unitInterval) (v : HalfSpaceInwardMotion.Half3) : HalfSpaceInwardMotion.Half3 :=
  blend (flatten v) a v

@[simp] theorem collapse_zero (v : HalfSpaceInwardMotion.Half3) : collapse 0 v = v := blend_zero _ _

@[simp] theorem collapse_one (v : HalfSpaceInwardMotion.Half3) : collapse 1 v = flatten v := by
  apply Subtype.ext
  simp [collapse,blend]

theorem collapse_fixed (a : unitInterval) (v : HalfSpaceInwardMotion.Half3)
    (hv : v ∉ halfInterior) : collapse a v = v := by
  apply Subtype.ext
  change (1-(a : ℝ)) • v.val + (a : ℝ) • (flatten v).val = v.val
  rw [flatten_fixed v hv,← add_smul,sub_add_cancel,one_smul]

theorem collapse_continuous :
    Continuous (fun p : unitInterval × HalfSpaceInwardMotion.Half3 => collapse p.1 p.2) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (continuous_flatten.comp continuous_snd)))

theorem collapse_mem_ball (v center : HalfSpaceInwardMotion.Half3)
    (hc : center.val 0 = 0) {r : ℝ} (hv : v ∈ Metric.ball center r) (a : unitInterval) :
    collapse a v ∈ Metric.ball center r :=
  blend_mem_ball _ _ _ ((flatten_dist_le v center hc).trans_lt hv) hv a

theorem collapse_interior (a : unitInterval) (ha : (a : ℝ) < 1)
    (v : HalfSpaceInwardMotion.Half3) (hv : v ∈ halfInterior) : collapse a v ∈ halfInterior := by
  change 0 < (1-(a : ℝ))*v.val 0 + (a : ℝ)*(flatten v).val 0
  rw [flatten_zero,mul_zero,add_zero]
  exact mul_pos (sub_pos.mpr ha) hv

end RauzyN4.HalfSpaceBoundaryCollapse

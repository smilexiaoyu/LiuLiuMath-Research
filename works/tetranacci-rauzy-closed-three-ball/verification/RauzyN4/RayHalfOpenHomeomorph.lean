import RauzyN4.HalfOpenSurfaceCompletion
import Mathlib.Tactic

noncomputable section
open Set Topology Classical

namespace RauzyN4.HalfOpenSurfaceCompletion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A literal end-coordinate change; infinity corresponds to the omitted
upper endpoint. No compactification theorem is hidden in this map. -/
def rayToHalfOpen : NonnegativeRay ≃ₜ HalfOpenInterval where
  toFun t := ⟨t.val / (1 + t.val),
    div_nonneg t.property (by have h : 0 ≤ t.val := t.property; linarith),
    (div_lt_one (by have h : 0 ≤ t.val := t.property; linarith)).mpr (by linarith)⟩
  invFun t := ⟨t.val / (1 - t.val), div_nonneg t.property.1 (sub_pos.mpr t.property.2).le⟩
  left_inv t := by
    apply Subtype.ext
    have ht : 0 ≤ t.val := t.property
    have h1 : 1 + t.val ≠ 0 := ne_of_gt (by linarith)
    have hf : t.val / (1 + t.val) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h2 : 1 - t.val / (1 + t.val) ≠ 0 := ne_of_gt (sub_pos.mpr hf)
    change t.val / (1 + t.val) / (1 - t.val / (1 + t.val)) = t.val
    field_simp [h1, h2]
    <;> ring
  right_inv t := by
    apply Subtype.ext
    have h1 : 1 - t.val ≠ 0 := ne_of_gt (sub_pos.mpr t.property.2)
    have hf : 0 ≤ t.val / (1 - t.val) :=
      div_nonneg t.property.1 (sub_pos.mpr t.property.2).le
    have h2 : 1 + t.val / (1 - t.val) ≠ 0 := ne_of_gt (by linarith)
    change t.val / (1 - t.val) / (1 + t.val / (1 - t.val)) = t.val
    field_simp [h1, h2]
    <;> ring
  continuous_toFun :=
    (continuous_subtype_val.div (continuous_const.add continuous_subtype_val)
      (fun t => ne_of_gt (by
        change 0 < 1 + (t : ℝ)
        have h : 0 ≤ (t : ℝ) := t.property
        linarith))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.div (continuous_const.sub continuous_subtype_val)
      (fun t => ne_of_gt (sub_pos.mpr t.property.2))).subtype_mk _

theorem transport_ray_product_completion (S : Type) [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [ChartedSpace E2 S]
    {X : Type} [TopologicalSpace X] (e : X ≃ₜ (S × NonnegativeRay)) :
    CompletionBoundaryCharts.HasBoundaryCompletion X :=
  transport_product_completion S
    (e.trans ((Homeomorph.refl S).prodCongr rayToHalfOpen))

end RauzyN4.HalfOpenSurfaceCompletion

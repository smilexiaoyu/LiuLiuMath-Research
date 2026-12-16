import RauzyN4.BingCofinalDenseCrossings
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open Set Metric

namespace RauzyN4.BingCofinalSphereImages

open BingRadialSuccessor (E A)
open BingOriginalDenseMarks (mark sphereParameter)
open BingCofinalDenseCrossings (Row accuracy)
open BingActualFixedWordThreeColor

set_option autoImplicit false
set_option Elab.async false

variable {T D : ℕ → Set E} {B : Set E} {H₀ : E ≃ₜ E} {tail : ℝ} {n : ℕ}

/-- Every point of the full final sphere is close to the original boundary.
The same row's finite net gives the reverse approximation. -/
theorem sphere_image_boundary_distance (row : Row T D B H₀ tail n) :
    (∀ z ∈ row.final '' A, ∃ p ∈ fixedWordBoundary, dist z p < accuracy tail n) ∧
    (∀ p ∈ fixedWordBoundary, ∃ z ∈ row.final '' A, dist p z < accuracy tail n) := by
  constructor
  · intro z hz
    by_cases inside : z ∈ ⋃ i, row.U i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp inside
      exact ⟨mark i.val, (mark i.val).property, mem_ball.mp (row.windows_near i hi)⟩
    · have same : row.final.symm z = row.incoming.symm z :=
        row.realized.batch.outside_inverse inside
      have old : z ∈ T row.stage := by
        obtain ⟨v, hv, eq⟩ := hz
        refine row.source_image.subset ⟨v, hv, ?_⟩
        change row.incoming v = z
        apply row.incoming.symm.injective
        rw [row.incoming.symm_apply_apply, ← same, ← eq, row.final.symm_apply_apply]
      exact Metric.mem_thickening_iff.mp (row.terminal_near old)
  · intro p hp
    obtain ⟨i, _, hy, near⟩ := row.realized.final_net p hp
    have hit : row.final (sphereParameter i.val : E) = row.y i :=
      (row.realized.moved_marks i).1
    change dist (row.final (sphereParameter i.val : E)) p < accuracy tail n at near
    rw [hit] at near
    exact ⟨row.y i, hy, (dist_comm _ _).trans_lt near⟩

theorem sphere_image_hausdorff_le (row : Row T D B H₀ tail n) :
    hausdorffDist (row.final '' A) fixedWordBoundary ≤ accuracy tail n := by
  have positive : 0 < accuracy tail n :=
    (BingCofinalDenseCrossings.totalDrift_nonneg row.incoming row.h row.j).trans_lt
      row.realized.total_cost.1
  obtain ⟨forward, backward⟩ := sphere_image_boundary_distance row
  refine hausdorffDist_le_of_mem_dist positive.le ?_ ?_
  · intro z hz
    obtain ⟨p, hp, near⟩ := forward z hz
    exact ⟨p, hp, near.le⟩
  · intro p hp
    obtain ⟨z, hz, near⟩ := backward p hp
    exact ⟨z, hz, near.le⟩

/-- The Hausdorff errors of the same final sphere images have a summable
upper bound whose sum is half the prescribed allowance. -/
theorem sphere_image_hausdorff_series (rows : (n : ℕ) → Row T D B H₀ tail n) :
    Summable (fun n => hausdorffDist ((rows n).final '' A) fixedWordBoundary) ∧
      (∑' n, hausdorffDist ((rows n).final '' A) fixedWordBoundary) ≤ tail/2 := by
  have bounded (n : ℕ) :
      hausdorffDist ((rows n).final '' A) fixedWordBoundary ≤ accuracy tail n :=
    sphere_image_hausdorff_le (rows n)
  have geometric := BingCofinalDenseCrossings.summable_accuracy tail
  have summable := Summable.of_nonneg_of_le (fun _ => hausdorffDist_nonneg) bounded geometric
  exact ⟨summable, (summable.tsum_le_tsum bounded geometric).trans_eq
    (BingCofinalDenseCrossings.tsum_accuracy tail)⟩

end RauzyN4.BingCofinalSphereImages

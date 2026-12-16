import RauzyN4.BingOriginalCompactReduction
import RauzyN4.BingStableLimitPatch

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingExteriorStability
open BingOriginalSphereRetraction BingActualPairedStage BingHereditarySchedule BingPairedRenewal
open BingOriginalCompactReduction BingStableLimitPatch R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

/-- The entire inverse chart, on a neighborhood of each genuine exterior
point, is exactly stationary after a finite stage. The collar width is
physical and prescribed independently of the unknown inverse moduli. -/
theorem exterior_inverse_stabilizes {a : E} {seed : Stage {a} univ} {Q Z α r ε η}
    (C : Chain seed Q Z α r ε η) {w : ℕ → ℝ} (shrinks : Tendsto w atTop (𝓝 0))
    (guard : ∀ n, (thickening (w n) (range e))ᶜ ⊆ Z n) {y : E} (hy : y ∈ euclideanOutside) :
    ∃ (V : Set E) (N : ℕ), IsOpen V ∧ y ∈ V ∧ V ⊆ euclideanOutside ∧
      ∀ n ≥ N, EqOn (C.stage n).chart.symm (C.stage N).chart.symm V := by
  have out : y ∉ euclideanTile := euclideanOutside_eq_compl.subset hy
  obtain ⟨D,hD,room⟩ := Metric.mem_nhds_iff.mp (euclideanTile_isClosed.isOpen_compl.mem_nhds out)
  obtain ⟨N,small⟩ := eventually_atTop.mp (shrinks.eventually (gt_mem_nhds (show 0 < D/3 by positivity)))
  let V := ball y (D/3)
  have sub : V ⊆ euclideanTileᶜ := (ball_subset_ball (by linarith : D/3 ≤ D)).trans room
  have shell : range e ⊆ euclideanTile := boundaryEmbedding_range_eq_frontier.subset.trans euclideanTile_isClosed.frontier_subset
  have step (n : ℕ) (hn : N ≤ n) : EqOn (C.stage (n+1)).chart.symm (C.stage n).chart.symm V := by
    intro z hz
    let b := C.step n
    have far : z ∉ thickening (w n) (range e) := by
      intro bad
      obtain ⟨q,hq,near⟩ := mem_thickening_iff.mp bad
      apply room (a := q) _ (shell hq)
      have hzy : dist z y < D/3 := hz
      exact mem_ball.mpr ((dist_triangle q z y).trans_lt (by linarith [small n hn,dist_comm z q]))
    have nop : z ∉ euclideanInside := fun inside => sub hz (interior_subset (euclideanInside_eq_interior ▸ inside))
    have fix : b.move.physical z = z := b.move.exterior nop
    apply (b.corrected.protectedInverse (guard n far)).trans
    rw [b.move.chart]
    change (C.stage n).chart.symm (b.move.physical.symm z) = _
    rw [b.move.physical.symm_apply_eq.mpr fix.symm]
  refine ⟨V,N,isOpen_ball,mem_ball_self (by positivity),euclideanOutside_eq_compl.symm ▸ sub,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ n hn ih => exact fun z hz => (step n hn hz).trans (ih hz)

/-- Every point of the physical original exterior has a singleton fiber
of the unconditional forward limit. -/
theorem original_exterior_singleton (C : OriginalChain) {y : E} (hy : y ∈ euclideanOutside) :
    ∃ (V : Set E) (N : ℕ), IsOpen V ∧ y ∈ V ∧ V ⊆ euclideanOutside ∧
      (∀ n ≥ N, EqOn (C.actual.stage n).chart.symm (C.actual.stage N).chart.symm V) ∧
      C.limit ⁻¹' V = (C.actual.stage N).chart ⁻¹' V ∧
      EqOn C.limit (C.actual.stage N).chart ((C.actual.stage N).chart ⁻¹' V) ∧
      ∀ z ∈ V, C.limit ⁻¹' {z} = {(C.actual.stage N).chart.symm z} := by
  have decay : Tendsto rate atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨V,N,op,mem,sub,stable⟩ := exterior_inverse_stabilizes C.actual decay (fun _ => subset_union_right) hy
  exact ⟨V,N,op,mem,sub,stable,stable_inverse_patch _ C.uniform op N stable⟩

end RauzyN4.BingExteriorStability

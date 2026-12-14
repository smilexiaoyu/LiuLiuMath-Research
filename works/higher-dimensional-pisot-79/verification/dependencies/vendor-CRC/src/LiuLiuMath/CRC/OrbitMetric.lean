import LiuLiuMath.CRC.CompactFactor
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Invariant metrics from equicontinuous real actions -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Set TopologicalSpace Topology Filter BoundedContinuousFunction

theorem orbit_metric {Z : Type} [m : MetricSpace Z] [CompactSpace Z] (b : Flow ℝ Z)
    (h : Equicontinuous b.toFun) :
    ∃ d : MetricSpace Z, d.toUniformSpace = m.toUniformSpace ∧
      ∀ t x y, @dist Z d.toDist (b t x) (b t y) = @dist Z d.toDist x y := by
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := Z)).isBounded
  let f (z : Z) : BoundedContinuousFunction ℝ Z := mkOfBound
    ⟨fun t => b t z,b.cont'.comp (continuous_id.prodMk continuous_const)⟩ C
    (fun _ _ => hC (mem_univ _) (mem_univ _))
  have fc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply Metric.continuousAt_iff.mpr
    intro ε he
    obtain ⟨δ,hd,hδ⟩ := Metric.equicontinuousAt_iff.mp (h z) (ε/2) (half_pos he)
    refine ⟨δ,hd,fun {y} hy => ?_⟩
    rw [dist_comm]
    apply lt_of_le_of_lt _ (half_lt_self he)
    exact (BoundedContinuousFunction.dist_le (half_pos he).le).mpr
      (fun t => (hδ y hy t).le)
  have hf : IsUniformEmbedding f := by
    let e (g : BoundedContinuousFunction ℝ Z) := g 0
    have he : UniformContinuous e := (lipschitz_eval_const (0:ℝ)).uniformContinuous
    apply IsUniformEmbedding.of_comp (CompactSpace.uniformContinuous_of_continuous fc) he
    have eq : e ∘ f = id := funext b.map_zero_apply
    rw [eq]
    exact ⟨⟨by change Filter.comap id _ = _; rw [Filter.comap_id]⟩,Function.injective_id⟩
  refine ⟨hf.comapMetricSpace f,rfl,?_⟩
  intro t x y
  change dist (f (b t x)) (f (b t y)) = dist (f x) (f y)
  apply le_antisymm
  · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    intro r
    change dist (b r (b t x)) (b r (b t y)) ≤ _
    rw [← b.map_add,← b.map_add]
    exact dist_coe_le_dist (f := f x) (g := f y) (r+t)
  · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    intro r
    have hd := dist_coe_le_dist (f := f (b t x)) (g := f (b t y)) (r-t)
    change dist (b (r-t) (b t x)) (b (r-t) (b t y)) ≤ _ at hd
    rw [← b.map_add,← b.map_add,sub_add_cancel] at hd
    exact hd

end LiuLiuMath.CRC

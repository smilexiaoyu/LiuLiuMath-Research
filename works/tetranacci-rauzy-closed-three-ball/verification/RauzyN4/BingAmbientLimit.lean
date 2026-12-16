import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-!
NOT_COMPILED research candidate. This is an analytic final-limit producer,
not a proof of the geometric G2 construction or BingSphereStraightening.

Actual intermediate ambient homeomorphisms are inputs. Uniform summable
bounds for both their forward maps and their inverse maps produce the final
homeomorphism; no candidate limit or target ambient collar is supplied.
The last theorem explains which two diameter bounds a supported geometric
step must pay. Smallness of the moved region alone does not pay the inverse
bound after conjugating by the current partial homeomorphism.
-/

noncomputable section
open Set Filter Topology Metric Classical

namespace RauzyN4.BingAmbientLimit

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Summable uniform increments produce an actual uniform limit, with a
pointwise error bound by the remaining tail of the original series. -/
theorem exists_uniformLimit_of_summable_dist
    {A X : Type*} [MetricSpace X] [CompleteSpace X]
    (F : ℕ → A → X) (d : ℕ → ℝ) (hd : Summable d)
    (hstep : ∀ n x, dist (F n x) (F (n + 1) x) ≤ d n) :
    ∃ f : A → X, TendstoUniformly F f atTop ∧
      ∀ n x, dist (F n x) (f x) ≤ ∑' m, d (n + m) := by
  choose f hf using fun x => cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable d (fun n => hstep n x) hd)
  have hbound : ∀ n x, dist (F n x) (f x) ≤ ∑' m, d (n + m) := by
    intro n x
    exact dist_le_tsum_of_dist_le_of_tendsto d (fun k => hstep k x) hd (hf x) n
  have htail : Tendsto (fun n => ∑' m, d (n + m)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add d
  refine ⟨f, ?_, hbound⟩
  apply Metric.tendstoUniformly_iff.mpr
  intro epsilon hepsilon
  filter_upwards [htail.eventually (gt_mem_nhds hepsilon)] with n hn x
  calc
    dist (f x) (F n x) = dist (F n x) (f x) := dist_comm _ _
    _ ≤ ∑' m, d (n + m) := hbound n x
    _ < epsilon := hn

/-- Both directions of the actual partial maps converge. Uniform
convergence and continuity pass the inverse equations to the limit. -/
theorem exists_homeomorph_of_summable_control
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (h : ℕ → X ≃ₜ X) (d : ℕ → ℝ) (hd : Summable d)
    (hforward : ∀ n x, dist (h n x) (h (n + 1) x) ≤ d n)
    (hinverse : ∀ n x, dist ((h n).symm x) ((h (n + 1)).symm x) ≤ d n) :
    ∃ H : X ≃ₜ X,
      TendstoUniformly (fun n => (h n : X → X)) H atTop ∧
      TendstoUniformly (fun n => ((h n).symm : X → X)) H.symm atTop ∧
      ∀ n x, dist (h n x) (H x) ≤ ∑' m, d (n + m) ∧
        dist ((h n).symm x) (H.symm x) ≤ ∑' m, d (n + m) := by
  obtain ⟨f, hf, hfb⟩ := exists_uniformLimit_of_summable_dist
    (fun n => (h n : X → X)) d hd hforward
  obtain ⟨g, hg, hgb⟩ := exists_uniformLimit_of_summable_dist
    (fun n => ((h n).symm : X → X)) d hd hinverse
  have hfc : Continuous f := hf.continuous
    (Eventually.of_forall fun n => (h n).continuous).frequently
  have hgc : Continuous g := hg.continuous
    (Eventually.of_forall fun n => (h n).symm.continuous).frequently
  have hleft : Function.LeftInverse g f := by
    intro x
    have hlim := hg.tendsto_comp hgc.continuousAt (hf.tendsto_at x)
    have hconst : Tendsto (fun n => (h n).symm (h n x)) atTop (𝓝 x) := by
      simpa only [Homeomorph.symm_apply_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
    exact tendsto_nhds_unique hlim hconst
  have hright : Function.RightInverse g f := by
    intro x
    have hlim := hf.tendsto_comp hfc.continuousAt (hg.tendsto_at x)
    have hconst : Tendsto (fun n => h n ((h n).symm x)) atTop (𝓝 x) := by
      simpa only [Homeomorph.apply_symm_apply] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
    exact tendsto_nhds_unique hlim hconst
  let H : X ≃ₜ X :=
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hfc
      continuous_invFun := hgc }
  exact ⟨H, hf, hg, fun n x => ⟨hfb n x, hgb n x⟩⟩

/-- A fixed set and the desired parameter trace are inherited by the
constructed ambient limit. The intermediate trace converges to the
specified original parameter map; no limit homeomorphism is an input. -/
theorem exists_homeomorph_with_fixed_set_and_trace
    {A X : Type*} [MetricSpace X] [CompleteSpace X]
    (h : ℕ → X ≃ₜ X) (d : ℕ → ℝ) (hd : Summable d)
    (hforward : ∀ n x, dist (h n x) (h (n + 1) x) ≤ d n)
    (hinverse : ∀ n x, dist ((h n).symm x) ((h (n + 1)).symm x) ≤ d n)
    (K : Set X) (hfix : ∀ n, EqOn (h n) id K)
    (p q : A → X)
    (htrace : ∀ a, Tendsto (fun n => h n (p a)) atTop (𝓝 (q a))) :
    ∃ H : X ≃ₜ X,
      TendstoUniformly (fun n => (h n : X → X)) H atTop ∧
      TendstoUniformly (fun n => ((h n).symm : X → X)) H.symm atTop ∧
      EqOn H id K ∧ (∀ a, H (p a) = q a) ∧ H '' range p = range q := by
  obtain ⟨H, hH, hHi, _⟩ :=
    exists_homeomorph_of_summable_control h d hd hforward hinverse
  have hHfix : EqOn H id K := by
    intro x hx
    have hc : Tendsto (fun n => h n x) atTop (𝓝 x) := by
      have heq : (fun n => h n x) = (fun _ : ℕ => x) :=
        funext fun n => hfix n hx
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hH.tendsto_at x) hc
  have hHtrace : ∀ a, H (p a) = q a := fun a =>
    tendsto_nhds_unique (hH.tendsto_at (p a)) (htrace a)
  refine ⟨H, hH, hHi, hHfix, hHtrace, ?_⟩
  apply Subset.antisymm
  · rintro y ⟨x, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (hHtrace a).symm⟩
  · rintro y ⟨a, rfl⟩
    exact ⟨p a, mem_range_self a, hHtrace a⟩

/-- A supported step pays the forward increment by its current support
diameter. The inverse increment is paid by the diameter of the support's
preimage under the current partial homeomorphism. Both are geometric
conditions on actual sets, not assumptions about a final inverse map. -/
theorem homeomorph_increment_bounds_of_supported_move
    {X : Type*} [MetricSpace X]
    (h q : X ≃ₜ X) (U : Set X) (hfix : EqOn q id Uᶜ)
    (hU : Bornology.IsBounded U) (hpre : Bornology.IsBounded (h.symm '' U)) :
    (∀ x, dist (h x) ((h.trans q) x) ≤ Metric.diam U) ∧
      ∀ x, dist (h.symm x) ((h.trans q).symm x) ≤ Metric.diam (h.symm '' U) := by
  have hmaps : MapsTo q U U := by
    intro x hx
    by_contra hnot
    have heq : q x = x := q.injective (hfix hnot)
    exact hnot (heq.symm ▸ hx)
  have hinvmaps : MapsTo q.symm U U := by
    intro x hx
    by_contra hnot
    have heq : x = q.symm x := by simpa using hfix hnot
    exact hnot (heq ▸ hx)
  have hinvfix : EqOn q.symm id Uᶜ := by
    intro x hx
    apply q.injective
    simpa only [Homeomorph.apply_symm_apply, id_eq] using (hfix hx).symm
  constructor
  · intro x
    change dist (h x) (q (h x)) ≤ Metric.diam U
    by_cases hx : h x ∈ U
    · exact Metric.dist_le_diam_of_mem hU hx (hmaps hx)
    · rw [hfix hx, id_eq, dist_self]
      exact Metric.diam_nonneg
  · intro x
    change dist (h.symm x) (h.symm (q.symm x)) ≤ Metric.diam (h.symm '' U)
    by_cases hx : x ∈ U
    · exact Metric.dist_le_diam_of_mem hpre
        (mem_image_of_mem h.symm hx) (mem_image_of_mem h.symm (hinvmaps hx))
    · rw [hinvfix hx, id_eq, dist_self]
      exact Metric.diam_nonneg

end RauzyN4.BingAmbientLimit

/- Generic proof from Baseline/KSpectraInvariant.lean at 02ddd73fc3d38a9d766f6fe23a22e3cd8a377f6e.
Only the module imports and enclosing namespace have changed. -/
import ADefs
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Analysis.SpecificLimits.Basic

/-! Invariant probabilities for continuous actions of the additive plane. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section
namespace Aperiodic76.Spectra
namespace Invariant

variable {X : Type} [MeasurableSpace X]

/-- Include time zero, so every average has positive length. -/
private def cesaro (u : ℕ → ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  let m : FiniteMeasure X :=
    (↑(n + 1) : ℝ≥0)⁻¹ • ∑ i ∈ Finset.range (n + 1), (u i).toFiniteMeasure
  have hm : m.mass = 1 := by
    unfold m
    rw [FiniteMeasure.mass, smul_apply, smul_eq_mul, sum_apply]
    simp only [ProbabilityMeasure.toFiniteMeasure_apply, ProbabilityMeasure.coeFn_univ,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  ⟨m, ⟨by rw [← FiniteMeasure.ennreal_mass, hm, ENNReal.coe_one]⟩⟩

private theorem cesaro_eq (u : ℕ → ProbabilityMeasure X) (n : ℕ) :
    (cesaro u n).toFiniteMeasure =
      (↑(n + 1) : ℝ≥0)⁻¹ • ∑ i ∈ Finset.range (n + 1), (u i).toFiniteMeasure :=
  rfl

private theorem map_cesaro {f : X → X} (hf : Measurable f)
    (u : ℕ → ProbabilityMeasure X) (n : ℕ) :
    (cesaro u n).map f = cesaro (fun i => (u i).map f) n := by
  apply ProbabilityMeasure.toMeasure_injective
  change (FiniteMeasure.mapHom hf (cesaro u n).toFiniteMeasure : Measure X) = _
  rw [cesaro_eq, map_smul, map_sum]
  rfl

/-- Shifting the orbit changes only the first and last terms. The additive
form of this identity avoids subtracting measures. -/
private theorem shift_cesaro {f : X → X} (hf : Measurable f)
    (u : ℕ → ProbabilityMeasure X) (step : ∀ i, (u i).map f = u (i + 1)) (n : ℕ) :
    ((cesaro u n).map f).toFiniteMeasure + (↑(n + 1) : ℝ≥0)⁻¹ • (u 0).toFiniteMeasure =
      (cesaro u n).toFiniteMeasure + (↑(n + 1) : ℝ≥0)⁻¹ • (u (n + 1)).toFiniteMeasure := by
  rw [map_cesaro hf, funext step, cesaro_eq, cesaro_eq, ← smul_add, ← smul_add]
  exact congrArg (fun m : FiniteMeasure X => (↑(n + 1) : ℝ≥0)⁻¹ • m)
    ((Finset.sum_range_succ' (fun i => (u i).toFiniteMeasure) (n + 1)).symm.trans
      (Finset.sum_range_succ _ _))

variable [TopologicalSpace X] [BorelSpace X]

private theorem endpoint_zero (v : ℕ → ProbabilityMeasure X) :
    Tendsto (fun n : ℕ => (↑(n + 1) : ℝ≥0)⁻¹ • (v n).toFiniteMeasure) atTop (𝓝 0) := by
  apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
  simp only [FiniteMeasure.mass, smul_apply, smul_eq_mul,
    ProbabilityMeasure.toFiniteMeasure_apply, ProbabilityMeasure.coeFn_univ, mul_one]
  exact (tendsto_add_atTop_iff_nat 1).2 (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0))

variable [TopologicalSpace.MetrizableSpace X]

private theorem fixed_of_cluster {f : X → X} (hf : Continuous f)
    (u : ℕ → ProbabilityMeasure X) (step : ∀ i, (u i).map f = u (i + 1))
    {ν : ProbabilityMeasure X} (h : MapClusterPt ν atTop (cesaro u)) : ν.map f = ν := by
  obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp h
  have ha := (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ν).comp hu
  have hb := ((ProbabilityMeasure.toFiniteMeasure_continuous.comp
    (ProbabilityMeasure.continuous_map hf)).tendsto ν).comp hu
  have he := tendsto_nhds_unique_of_eventuallyEq
    (hb.add ((endpoint_zero (fun _ => u 0)).mono_left hU))
    (ha.add ((endpoint_zero (fun n => u (n + 1))).mono_left hU))
    (Eventually.of_forall (shift_cesaro hf.measurable u step))
  rw [add_zero, add_zero] at he
  exact (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).injective he

private theorem extend_invariance [CompactSpace X]
    (a : (P) → X → X) (zero : ∀ x, a 0 x = x)
    (add : ∀ s t x, a (s + t) x = a s (a t x)) (hc : ∀ t, Continuous (a t))
    (μ : ProbabilityMeasure X) (t : P) :
    ∃ ν : ProbabilityMeasure X, ν.map (a t) = ν ∧
      ∀ s, μ.map (a s) = μ → ν.map (a s) = ν := by
  have push (ρ : ProbabilityMeasure X) (r s : P) :
      (ρ.map (a r)).map (a s) = ρ.map (a (s + r)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map (hc s).measurable (hc r).measurable,
      show a (s + r) = a s ∘ a r from funext (add s r)]
  let u (i : ℕ) := μ.map (a (i • t))
  have init : u 0 = μ := by
    unfold u
    rw [zero_smul, show a 0 = id from funext zero]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  have step (i : ℕ) : (u i).map (a t) = u (i + 1) := by
    unfold u
    rw [push, succ_nsmul, add_comm t]
  obtain ⟨ν, _, hν⟩ := isCompact_univ.exists_mapClusterPt
    (f := atTop) (u := cesaro u) (by simp)
  refine ⟨ν, fixed_of_cluster (hc t) u step hν, ?_⟩
  intro s hs
  -- Commutation propagates every previous invariance along the entire orbit.
  have old (i : ℕ) : (u i).map (a s) = u i := by
    induction i with
    | zero => rwa [init]
    | succ i ih => rw [← step, push, add_comm s t, ← push, ih]
  have closed : IsClosed {ρ : ProbabilityMeasure X | ρ.map (a s) = ρ} :=
    isClosed_eq (ProbabilityMeasure.continuous_map (hc s)) continuous_id
  apply closed.mem_of_mapClusterPt hν
  refine Eventually.of_forall fun n => ?_
  change (cesaro u n).map (a s) = cesaro u n
  rw [map_cesaro (hc s).measurable, funext old]

/-- Every continuous action of the additive plane on a nonempty compact
metrizable space admits an invariant Borel probability measure. -/
theorem exists_prob {X : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (a : (P) → X → X) (zero : ∀ x, a 0 x = x)
    (add : ∀ s t x, a (s + t) x = a s (a t x))
    (cont : Continuous (Function.uncurry a)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ t, MeasurePreserving (a t) μ μ := by
  have hc (t : P) : Continuous (a t) :=
    cont.comp (continuous_const.prodMk continuous_id)
  let K (t : P) := {μ : ProbabilityMeasure X | μ.map (a t) = μ}
  have hK (t) : IsClosed (K t) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (hc t)) continuous_id
  have finite (s : Finset (P)) : (⋂ t ∈ s, K t).Nonempty := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨(Measure.dirac x).toProbabilityMeasure, by simp⟩
    | @insert t s _ ih =>
      obtain ⟨μ, hμ⟩ := ih
      obtain ⟨ν, ht, hprev⟩ := extend_invariance a zero add hc μ t
      refine ⟨ν, mem_iInter₂.mpr ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ht
      · exact hprev r (mem_iInter₂.mp hμ r hr)
  obtain ⟨μ, hμ⟩ := CompactSpace.iInter_nonempty hK finite
  refine ⟨μ, inferInstance, fun t => ⟨(hc t).measurable, ?_⟩⟩
  exact congrArg ProbabilityMeasure.toMeasure (show μ.map (a t) = μ from mem_iInter.mp hμ t)

end Invariant

#print axioms Invariant.exists_prob

end Aperiodic76.Spectra

import AFullPhysical
import ATopologyCompact
import AInvariant

/-! Nonvacuity of the spectral conclusion, using the nested concrete seed
and the invariant-probability theorem on the compact metrizable legal hull. -/

noncomputable section
open Set MeasureTheory
namespace Aperiodic76.Concrete

/-- An invariant probability on this specific full legal hull, with the
physical real-plane action and its literal complex L² pullbacks. -/
theorem concrete_exists_not_dense_real :
    ∃ μ : Measure (Hull (rule K)), IsProbabilityMeasure μ ∧
      ∃ hμ : ∀ s : ℝ × ℝ, MeasurePreserving (Hull.actReal s) μ μ,
        ¬ Dense (Submodule.span ℂ {g : Lp ℂ 2 μ | ∃ χ : AddChar (ℝ × ℝ) Circle,
          Continuous χ ∧ ∀ s, Lp.compMeasurePreserving (Hull.actReal s) (hμ s) g =
            (χ s : ℂ) • g} : Set (Lp ℂ 2 μ)) := by
  have hne : Nonempty (Hull (rule K)) := actualHull_nonempty
  have hc : CompactSpace (Hull (rule K)) := concreteInput.compact_hull
  have hm : TopologicalSpace.MetrizableSpace (Hull (rule K)) := concreteInput.metrizable_hull
  obtain ⟨μ, hp, hinv⟩ := Spectra.Invariant.exists_prob (X := Hull (rule K))
    Hull.act Hull.act_zero Hull.act_add (Hull.continuous_act _)
  have hμ : ∀ s : ℝ × ℝ, MeasurePreserving (Hull.actReal s) μ μ :=
    fun s => hinv (Hull.ofRealPlane s)
  exact ⟨μ, hp, hμ, concrete_not_dense_real hμ⟩

end Aperiodic76.Concrete

#print axioms Aperiodic76.Concrete.concrete_exists_not_dense_real

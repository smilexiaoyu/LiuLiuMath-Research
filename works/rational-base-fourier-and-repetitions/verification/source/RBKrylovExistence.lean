module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

public section

open MeasureTheory
namespace RationalBase

theorem compact_continuous_invariant_probability {Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    [CompactSpace Y] [Nonempty Y] (T : Y→Y) (hT : Continuous T) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ := by
  obtain ⟨μ,hμ,-,hprob⟩ := exists_measurePreserving_probabilityMeasure hT
  exact ⟨μ,hprob,hμ⟩

#print axioms compact_continuous_invariant_probability
end RationalBase

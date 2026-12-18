import RBHullMeasureTypes
import RBKrylovExistence

open MeasureTheory
namespace RationalBase

theorem windowHull_exists_prob {A I : Type*} [AddCommMonoidWithOne I]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] (x : Nat→A)
    [Nonempty (WindowHull (I:=I) x)] : HasInvariantProbability (I:=I) x := by
  let Y := WindowHull (I:=I) x
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  letI : CompactSpace Y := isCompact_univ_iff.mp (isCompact_iff_isCompact_univ.mp (isClosed_windowHull (I:=I) x).isCompact)
  have hcont : Continuous (hullStep (I:=I) x) := hullStep_continuous x
  exact compact_continuous_invariant_probability (hullStep x) hcont

#print axioms windowHull_exists_prob
end RationalBase

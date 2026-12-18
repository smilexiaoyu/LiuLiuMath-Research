import RBHullCylinders
import RBHullMeasureTypes

open scoped Topology
open Set Filter MeasureTheory

namespace RationalBase

theorem windowHull_unique_probability {A I : Type*} [AddCommMonoidWithOne I]
    [Countable I] [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (hI : finiteWindows I) (x : Nat→A) [Nonempty (WindowHull (I:=I) x)]
    (hx : HasUniformOffsetFrequencies x) (he : HasInvariantProbability (I:=I) x) :
    HasUniqueInvariantProbability (I:=I) x := by
  classical
  let Y := WindowHull (I:=I) x
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  obtain ⟨μ,hprob,hμ⟩ := he
  refine ⟨μ,⟨hprob,hμ⟩,?_⟩
  intro ν hν
  let C : Set (Set Y) := hullCylinders (I:=I) x
  have hc (B : Set Y) : ∃ r : ℝ, B∈C →
      ∀ y : Y,Tendsto (fun N=>visitsAverage (hullStep x) B N y) atTop (𝓝 r) := by
    by_cases h : B∈C
    · obtain ⟨S,z,rfl⟩ := h
      obtain ⟨r,hr⟩ := hull_cylinder_frequency hI x hx S z
      exact ⟨r,fun _=>hr⟩
    · exact ⟨0,fun hh=>(h hh).elim⟩
  choose v hv using hc
  have hgen : ‹MeasurableSpace Y›=MeasurableSpace.generateFrom C :=
    (hullCylinders_basis (I:=I) x).borel_eq_generateFrom
  letI : IsProbabilityMeasure μ := hprob
  letI : IsProbabilityMeasure ν := hν.1
  exact invariant_probability_unique_of_visit_frequencies (hullStep x) C
    (hullCylinders_pi x) hgen v (fun B hB=>hv B hB) ν μ hν.2 hμ

end RationalBase

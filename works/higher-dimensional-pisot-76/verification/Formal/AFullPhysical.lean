import APhysicalBridge
import AGInput

/-! Specialization to the actual four closed supports, digits, expansion,
and concrete geometric input built from the nested seed tiling. -/

noncomputable section
open Set MeasureTheory
namespace Aperiodic76.Concrete
local notation "Q" => inflate (rule K)

private theorem physical_input : HasInput (rule K) := ⟨concreteInput, concreteInput_toRule⟩

/-- Complete local supertiles, for every actual legal plane tiling. -/
theorem concrete_realize_at {T : Patch} (hT : Legal (rule K) T) (n : ℕ) (w : P) :
    ∃ i b y, y ∈ K i ∧ w = b + Q n y ∧ CompleteSupertile (rule K) T i n b :=
  physical_input.realize_at hT n w

/-- Each of the actual shifts is realized by a same-label pair in each state. -/
theorem concrete_return_in_hull (U : Hull (rule K)) (n : ℕ) :
    ∃ i a, (i, a) ∈ U.1 ∧ (i, a + Q n returnVector) ∈ U.1 := by
  obtain ⟨g, _, good⟩ := Physical.good_region physical_input U n 0
  obtain ⟨i, a, ha, ha', _⟩ := good g (by norm_num [Hull.Trial.Near])
  exact ⟨i, a, ha, (Hull.mem_act _ _ _ _).mp ha'⟩

/-- Both normalized centers and the matching/missing anchor are constructed
from the concrete geometry and the finite paths, uniformly on the full hull. -/
theorem concrete_twoScaleWitnesses :
    Hull.TwoScaleWitnesses (rule K) (fun n => Q n returnVector)
      10 30 (6 * alpha^7) 6 (1/8) :=
  twoScaleWitnesses_of_input physical_input

/-- A measure-independent finite translation cover with no hypotheses. -/
theorem concrete_finiteCover :
    ∃ F E : Finset P, Spectrum.FiniteTranslationCover Hull.act
      (Hull.anchorBox (rule K) (1/100)) (fun n => Q n returnVector)
      10 30 (↥F × ↥F × ↥E) :=
  Hull.finiteCover_of_twoScale (by norm_num) (by norm_num)
    concrete_twoScaleWitnesses (concrete_crossSeparation K 10)

variable {μ : Measure (Hull (rule K))} [IsProbabilityMeasure μ]

/-- Real-plane joint eigenfunctions do not span L² densely for any
invariant probability on the actual hull. -/
theorem concrete_not_dense_real
    (hμ : ∀ s : ℝ × ℝ, MeasurePreserving (Hull.actReal s) μ μ) :
    ¬ Dense (Submodule.span ℂ {g : Lp ℂ 2 μ | ∃ χ : AddChar (ℝ × ℝ) Circle,
      Continuous χ ∧ ∀ s, Lp.compMeasurePreserving (Hull.actReal s) (hμ s) g = (χ s : ℂ) • g}
      : Set (Lp ℂ 2 μ)) := by
  obtain ⟨_, _, hc⟩ := concrete_finiteCover
  exact Hull.not_dense_real_of_anchor_cover hμ hc

/-- The same statement for translations in complex plane coordinates. -/
theorem concrete_not_dense
    (hμ : ∀ s : P, MeasurePreserving (Hull.act s) μ μ) :
    ¬ Dense (Submodule.span ℂ {g : Lp ℂ 2 μ | ∃ χ : AddChar P Circle,
      Continuous χ ∧ ∀ s, Lp.compMeasurePreserving (Hull.act s) (hμ s) g = (χ s : ℂ) • g}
      : Set (Lp ℂ 2 μ)) := by
  obtain ⟨_, _, hc⟩ := concrete_finiteCover
  exact Hull.not_dense_of_anchor_cover hμ hc

end Aperiodic76.Concrete

#print axioms Aperiodic76.Concrete.concrete_realize_at
#print axioms Aperiodic76.Concrete.concrete_return_in_hull
#print axioms Aperiodic76.Concrete.concrete_twoScaleWitnesses
#print axioms Aperiodic76.Concrete.concrete_finiteCover
#print axioms Aperiodic76.Concrete.concrete_not_dense_real
#print axioms Aperiodic76.Concrete.concrete_not_dense

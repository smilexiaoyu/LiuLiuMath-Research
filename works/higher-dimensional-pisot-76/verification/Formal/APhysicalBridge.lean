import APhysicalRegions

/-! Assemble the two-scale witnesses on the actual hull, with no spectral or
coincidence assumption. The intermediate argument is just an ordinary
Framework Input whose underlying rule is the concrete rule on the actual K. -/

noncomputable section
open Set MeasureTheory
namespace Aperiodic76.Concrete
open Physical
local notation "Q" => inflate (rule K)

/-- Place the smaller test inside the larger agreement region. The tile
covering their combined trial point is common at level m. Its interior
point is still inside the level-n disagreement region. -/
theorem twoScaleWitnesses_of_input (H : HasInput (rule K)) :
    Hull.TwoScaleWitnesses (rule K) (fun n => Q n returnVector)
      10 30 (6 * alpha^7) 6 (1/8) := by
  intro m n hn hmn U
  obtain ⟨g, hg, good⟩ := good_region H U m 0
  refine ⟨g, hg, ?_⟩
  intro i _ hi
  obtain ⟨h, hh, bad⟩ := bad_region H U n (Q m i)
  refine ⟨h, hh, ?_⟩
  intro j hj hj'
  obtain ⟨v, hv, hv'⟩ := large_adjust hmn hj
  obtain ⟨l, a, ha, hm, hbox⟩ := good (i + v) (near_adjust hi hv' (by norm_num))
  rw [zero_add, inflate_add, hv] at hbox
  refine ⟨a, hbox, ⟨l, ha⟩, ⟨l, hm⟩, ?_⟩
  obtain ⟨v', he, he'⟩ := small_adjust hn hbox
  apply bad (j + v') (near_adjust hj' he' le_rfl) l a ha
  rw [inflate_add, he]
  abel

/-- The fixed finite family in the actual hull, in physical coordinates. -/
theorem finiteCover_of_input (H : HasInput (rule K)) :
    ∃ F E : Finset P, Spectrum.FiniteTranslationCover Hull.act
      (Hull.anchorBox (rule K) (1/100)) (fun n => Q n returnVector) 10 30 (↥F × ↥F × ↥E) :=
  Hull.finiteCover_of_twoScale (by norm_num) (by norm_num)
    (twoScaleWitnesses_of_input H) (concrete_crossSeparation K 10)

/-- A form convenient for assembling the result on an Input's own hull. -/
theorem input_finiteCover (S : Input) (hr : S.toRule = rule K) :
    ∃ F E : Finset P, Spectrum.FiniteTranslationCover Hull.act
      (Hull.anchorBox S.toRule (1/100)) (fun n => inflate S.toRule n returnVector)
      10 30 (↥F × ↥F × ↥E) := by
  rw [hr]
  exact finiteCover_of_input ⟨S, hr⟩

/-- The statement is about actual complex L² pullbacks, for any invariant
probability. There is no separate geometric or spectral premise. -/
theorem input_not_dense_real (S : Input) (hr : S.toRule = rule K)
    {μ : Measure (Hull S.toRule)} [IsProbabilityMeasure μ]
    (hμ : ∀ s : ℝ × ℝ, MeasurePreserving (Hull.actReal s) μ μ) :
    ¬ Dense (Submodule.span ℂ {g : Lp ℂ 2 μ | ∃ χ : AddChar (ℝ × ℝ) Circle,
      Continuous χ ∧ ∀ s, Lp.compMeasurePreserving (Hull.actReal s) (hμ s) g = (χ s : ℂ) • g}
      : Set (Lp ℂ 2 μ)) := by
  obtain ⟨_, _, hc⟩ := input_finiteCover S hr
  exact Hull.not_dense_real_of_anchor_cover hμ hc

end Aperiodic76.Concrete

#print axioms Aperiodic76.Concrete.twoScaleWitnesses_of_input
#print axioms Aperiodic76.Concrete.finiteCover_of_input
#print axioms Aperiodic76.Concrete.input_finiteCover
#print axioms Aperiodic76.Concrete.input_not_dense_real

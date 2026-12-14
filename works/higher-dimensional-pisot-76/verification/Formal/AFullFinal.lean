import AActualSpectrum
import AGDistinct
import AGPisot
import AGActualWitness

/-! A concrete counterexample to the completely aperiodic version of
Conjecture 7.6. Every geometric and dynamical object in the conclusion is
the actual four-support substitution `rule K` and its entire legal hull.
No spectral, overlap, period or existence assumption is supplied. -/

noncomputable section
open Set MeasureTheory Polynomial Matrix
namespace Aperiodic76.Concrete

/-- Every point of the full legal hull has trivial physical real-plane
translation stabilizer. -/
theorem actualHull_no_period_real (T : Hull (rule K)) (v : ℝ × ℝ)
    (hv : Hull.actReal v T = T) : v = 0 := by
  apply Hull.ofRealPlane.injective
  rw [map_zero]
  exact legal_no_nonzero_period K T.2 (Hull.ofRealPlane v)
    (congrArg Subtype.val hv)

/-- The full counterexample, with the geometric assumptions, actual Jordan
presentation, irreducible incidence polynomial, nonvacuity, aperiodicity,
and the literal complex L² conclusion displayed together. -/
theorem aperiodic_pisot76_counterexample :
    (Fintype.card Label = 4 ∧ ∀ (i j : Label) (t : P),
      (∀ p : P, p ∈ K i ↔ p + t ∈ K j) → i = j) ∧
    (∀ i : Label, IsCompact (K i) ∧ closure (interior (K i)) = K i ∧
      (interior (K i)).Nonempty) ∧
    (∀ (i : Label) (p : P), p ∈ K i ↔
      ∃ e ∈ digits i, expansion p - e.2 ∈ K e.1) ∧
    (∀ (i : Label) (d : Tile), d ∈ digits i →
      ∀ (e : Tile), e ∈ digits i → ∀ p : P,
      p - d.2 ∈ interior (K d.1) →
      p - e.2 ∈ interior (K e.1) → d = e) ∧
    Primitive (rule K) ∧ FLC (rule K) ∧ Nonempty (Hull (rule K)) ∧
    (∀ p : P, realCoordinates (expansion p) =
      expansionMatrix *ᵥ realCoordinates p) ∧
    (expansionMatrix = Matrix.reindex jordanIndex jordanIndex
      (Matrix.blockDiagonal jordanBlocks)) ∧
    (∀ z : ℂ, (expansionMatrix.charpoly.map (algebraMap ℝ ℂ)).IsRoot z →
      1 < ‖z‖) ∧
    (∀ (z : ℂ) (r : ℕ), 0 < blockMultiplicity z r →
      IsIntegral ℤ z ∧ ∀ w : ℂ, IsConjRoot ℚ z w → 1 ≤ ‖w‖ →
        blockMultiplicity w r = blockMultiplicity z r) ∧
    Irreducible ((incidence (rule K)).charpoly.map (Int.castRingHom ℚ)) ∧
    (∀ (T : Hull (rule K)) (v : ℝ × ℝ), Hull.actReal v T = T → v = 0) ∧
    (∃ μ : Measure (Hull (rule K)), IsProbabilityMeasure μ ∧
      ∀ v : ℝ × ℝ, MeasurePreserving (Hull.actReal v) μ μ) ∧
    (∀ (μ : Measure (Hull (rule K))) (_ : IsProbabilityMeasure μ)
      (hμ : ∀ v : ℝ × ℝ, MeasurePreserving (Hull.actReal v) μ μ),
      ¬ Dense (Submodule.span ℂ
        {g : Lp ℂ 2 μ | ∃ χ : AddChar (ℝ × ℝ) Circle,
          Continuous χ ∧ ∀ v : ℝ × ℝ,
            Lp.compMeasurePreserving (Hull.actReal v) (hμ v) g =
              (χ v : ℂ) • g} : Set (Lp ℂ 2 μ))) := by
  refine ⟨exactly_four_translation_prototypes,
    (fun i => ⟨K_compact i, K_regular i, K_inside i⟩),
    K_equation, K_disjoint, primitive K, concrete_flc K, actualHull_nonempty,
    expansion_coordinates, jordan_presentation, expansion_expansive,
    jordan_pisot, incidence_charpoly_irreducible_rat K,
    actualHull_no_period_real, ?_, ?_⟩
  · obtain ⟨μ, hp, hμ, _⟩ := concrete_exists_not_dense_real
    exact ⟨μ, hp, hμ⟩
  · intro μ hp hμ
    let := hp
    exact concrete_not_dense_real hμ

#print axioms actualHull_no_period_real
#print axioms aperiodic_pisot76_counterexample
#check @aperiodic_pisot76_counterexample

end Aperiodic76.Concrete

import AFullFinal

/-! Independent endpoint checks: the hull is the complete physical legal
tiling set, its sigma algebra is Borel, and its action literally subtracts
the real-plane parameter from each actual tile anchor. -/

noncomputable section
open Set MeasureTheory
namespace Aperiodic76.Concrete

theorem audit_legal_iff (T : Set (Label × ℂ)) : Legal (rule K) T ↔
    (∀ x : ℂ, ∃ d ∈ T, x - d.2 ∈ K d.1) ∧
    (∀ d ∈ T, ∀ e ∈ T, ∀ x : ℂ,
      x - d.2 ∈ interior (K d.1) →
      x - e.2 ∈ interior (K e.1) → d = e) ∧
    (∀ F : Set (Label × ℂ), F.Finite → F ⊆ T →
      ∃ (m : Label) (n : ℕ) (t : ℂ),
        ∀ d ∈ F, Path (rule K) m n d.1 (d.2 - t)) :=
  ⟨fun h => ⟨h.cover, h.separate, h.language⟩,
    fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem audit_borel : Hull.instMeasurable (rule K) = borel (Hull (rule K)) := rfl

theorem audit_actual_action (v : ℝ × ℝ) (T : Hull (rule K)) :
    (Hull.actReal v T).val =
      {d : Label × ℂ | (d.1, d.2 + point v.1 v.2) ∈ T.val} := rfl

theorem audit_literal_aperiodicity (T : Hull (rule K)) (v : ℝ × ℝ)
    (hv : {d : Label × ℂ | (d.1, d.2 + point v.1 v.2) ∈ T.val} = T.val) :
    v = 0 := by
  apply actualHull_no_period_real T v
  exact Subtype.ext hv

theorem audit_literal_spectrum (μ : Measure (Hull (rule K)))
    [IsProbabilityMeasure μ]
    (hμ : ∀ v : ℝ × ℝ, MeasurePreserving
      (fun T : Hull (rule K) =>
        ⟨{d | (d.1, d.2 + point v.1 v.2) ∈ T.val},
          T.property.shift (point v.1 v.2)⟩) μ μ) :
    ¬ Dense (Submodule.span ℂ
      {g : Lp ℂ 2 μ | ∃ χ : AddChar (ℝ × ℝ) Circle,
        Continuous χ ∧ ∀ v : ℝ × ℝ,
          Lp.compMeasurePreserving
            (fun T : Hull (rule K) =>
              ⟨{d | (d.1, d.2 + point v.1 v.2) ∈ T.val},
                T.property.shift (point v.1 v.2)⟩)
            (hμ v) g = (χ v : ℂ) • g} : Set (Lp ℂ 2 μ)) :=
  concrete_not_dense_real hμ

#print axioms audit_legal_iff
#print axioms audit_borel
#print axioms audit_actual_action
#print axioms audit_literal_aperiodicity
#print axioms audit_literal_spectrum

end Aperiodic76.Concrete

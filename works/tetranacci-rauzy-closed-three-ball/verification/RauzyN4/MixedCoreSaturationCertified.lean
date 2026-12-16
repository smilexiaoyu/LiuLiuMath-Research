import RauzyN4.MixedCoreStepProduction

/-! Construct a finite actual mixed trace with a genuinely two-sided terminal.

Every step is produced on the same whole-core state space. The intrinsic
boundary cost is proved to decrease from the actual local surgery and the
complete untouched remainder. No cost inequality is stored in the edge.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MixedCoreSaturationCertified

open MixedCoreGoal ActualBoundaryComplexityGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

/-- The entire new boundary has strictly smaller intrinsic cost, including
every retained component on both sides of an internal separating cut. -/
theorem actual_component_step_strict
    (hdim : Module.finrank ℝ E = 3) {next current : MultiCoreIn U}
    (h : ActualComponentMixedStep next current) : cost next < cost current := by
  obtain ⟨a, B, hBfin, hB, hBspace, c, D, r, hr, hboundary, hnon, hcases⟩ := h
  let A := connectedComponentComplex current.complex a
  letI : Finite A.faces := (connectedComponentComplex_faces_finite current.complex a).to_subtype
  letI : Finite B.faces := hBfin.to_subtype
  have hA : IsCombinatorialManifoldWithBoundary 3 A := current.manifold.connectedComponentComplex a
  have hcover : current.carrier = A.space ∪ B.space := by
    rw [hBspace]
    ext x
    constructor
    · intro hx
      by_cases hxa : x ∈ A.space
      · exact Or.inl hxa
      · exact Or.inr ⟨hx, hxa⟩
    · rintro (hx | hx)
      · exact ActualCoreComponents.component_subset current.complex a hx
      · exact hx.1
  have hdis : Disjoint A.space B.space := by
    apply disjoint_left.mpr
    intro x hxa hxB
    exact (hBspace.subset hxB).2 hxa
  rcases hcases with hinner | houter
  · obtain ⟨_hDA, _hDfront, d, _hsep, _hnsep, hnext⟩ := hinner
    exact DisjointCoreComplexity.actual_interior_replacement_strict
      current.complex next.complex A B hA hB hdim D U r d c hboundary hnon
      hcover hdis hnext
  · obtain ⟨_hDC, _hDU, d, hnext⟩ := houter
    letI : Finite d.complex.faces := d.finite_faces.to_subtype
    have hnewdis : Disjoint d.complex.space B.space := by
      apply disjoint_left.mpr
      intro x hx hxB
      exact (d.union_inside (d.union_eq.subset hx)).2 hxB
    exact DisjointCoreComplexity.actual_exterior_replacement_strict
      current.complex next.complex A B hA hB hdim D (U \ B.space) r d c hboundary hnon
      hcover hdis hnext hnewdis

theorem actual_steps_wellFounded (hdim : Module.finrank ℝ E = 3) :
    WellFounded (ActualComponentMixedStep (U := U)) := by
  apply Subrelation.wf (r := fun A B : MultiCoreIn U => cost A < cost B) ?_
    (measure (cost (U := U))).wf
  intro A B h
  exact actual_component_step_strict hdim h

theorem actual_trace_length_add_final_le_initial
    (hdim : Module.finrank ℝ E = 3) {A B : MultiCoreIn U} {n : ℕ}
    (h : ActualMixedTrace A B n) : n + cost B ≤ cost A := by
  induction h with
  | refl C => simp
  | cons hs ht ih =>
    have hs' := actual_component_step_strict hdim hs
    omega

/-- The terminal and its whole finite trace are constructed. At each stage,
failure of either boundary map produces the next genuine mixed edge. -/
theorem exists_terminal
    (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3) (C : MultiCoreIn U) :
    ∃ (n : ℕ) (T : MultiCoreIn U),
      ActualMixedTrace C T n ∧ BiIncompressible hdim T := by
  apply (actual_steps_wellFounded (U := U) hdim).induction C
  intro A ih
  by_cases hbi : BiIncompressible hdim A
  · exact ⟨0, A, ActualMixedTrace.refl A, hbi⟩
  · obtain ⟨B, hBA⟩ := MixedCoreStepProduction.exists_step_of_not_biincompressible hU hdim A hbi
    obtain ⟨n, T, htrace, hterminal⟩ := ih B hBA
    exact ⟨n + 1, T, ActualMixedTrace.cons hBA htrace, hterminal⟩

/-- Consume the independently frozen goal, with no additional geometric
assumptions and no supplied terminal state or finite sequence. -/
theorem original_frozen_goal : FrozenMixedCoreGoal (E := E) := by
  intro U hU hdim C
  obtain ⟨n, T, htrace, hterminal⟩ := exists_terminal hU hdim C
  exact ⟨n, T, htrace, hterminal, actual_trace_length_add_final_le_initial hdim htrace⟩

end RauzyN4.MixedCoreSaturationCertified

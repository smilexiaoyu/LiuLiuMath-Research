import RauzyN4.MixedTraceStepImage

/-! Finite ambient normal reconstruction along the actual mixed trace.

The unchanged ambient basepoint is independent of the moving core carriers.
Each supplementary loop retains its actual inner-surgery origin and its
ambient connector. No source injectivity, free independence, terminal
nesting, or terminal generator-preservation is asserted.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MixedTraceNormalReconstruction

open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

/-- The entire actual state trace together with the at-most-one actual loop
chosen at each step. In particular, no terminal component is discarded and
no old supplementary loop disappears in a later replacement. -/
inductive SupplementedTrace (b : U) :
    MultiCoreIn U → MultiCoreIn U → ℕ → List (FundamentalGroup U b) → Prop
  | refl (C : MultiCoreIn U) : SupplementedTrace b C C 0 []
  | cons {A B C : MultiCoreIn U} {n : ℕ}
      {L M : List (FundamentalGroup U b)} :
      ActualComponentMixedStep B A → L.length ≤ 1 →
      (∀ g ∈ L, ActualStepLoop B A b g) →
      SupplementedTrace b B C n M →
      SupplementedTrace b A C (n + 1) (L ++ M)

theorem SupplementedTrace.actualTrace {b : U}
    {A T : MultiCoreIn U} {n : ℕ} {L : List (FundamentalGroup U b)}
    (h : SupplementedTrace b A T n L) : ActualMixedTrace A T n := by
  induction h with
  | refl C => exact ActualMixedTrace.refl C
  | cons hs hlen hsource ht ih => exact ActualMixedTrace.cons hs ih

theorem SupplementedTrace.length_le {b : U}
    {A T : MultiCoreIn U} {n : ℕ} {L : List (FundamentalGroup U b)}
    (h : SupplementedTrace b A T n L) : L.length ≤ n := by
  induction h with
  | refl C => simp
  | cons hs hlen hsource ht ih =>
    rw [List.length_append]
    omega

theorem SupplementedTrace.actual_origin {b : U}
    {A T : MultiCoreIn U} {n : ℕ} {L : List (FundamentalGroup U b)}
    (h : SupplementedTrace b A T n L) :
    ∀ g ∈ L, ∃ (current next : MultiCoreIn U),
      ActualComponentMixedStep next current ∧ ActualStepLoop next current b g := by
  induction h with
  | refl C => simp
  | @cons A B C n L M hs hlen hsource ht ih =>
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact ⟨A, B, hs, hsource g hg⟩
    · exact ih g hg

/-- The loop list and its geometric origins are produced from the given
actual finite trace. Its normal image bound is proved by induction, using
the internally derived one-step reconstruction rather than a supplied
subgroup-generation premise. -/
theorem from_actual_trace (b : U) {A T : MultiCoreIn U} {n : ℕ}
    (h : ActualMixedTrace A T n) :
    ∃ L : List (FundamentalGroup U b), SupplementedTrace b A T n L ∧
      carriedNormal A.carrier A.inside b ≤
        Subgroup.normalClosure (carriedLoops T.carrier T.inside b ∪ loopSet L) := by
  induction h with
  | refl C =>
    exact ⟨[], SupplementedTrace.refl C, by simp [carriedNormal]⟩
  | @cons A B T n hs ht ih =>
    obtain ⟨M, hM, htail⟩ := ih
    obtain ⟨L, hlen, hsource, hstep⟩ := actual_step_supplement hs b
    let P : Subgroup (FundamentalGroup U b) :=
      Subgroup.normalClosure (carriedLoops T.carrier T.inside b ∪ loopSet (L ++ M))
    have hfinal : Subgroup.normalClosure
        (carriedLoops T.carrier T.inside b ∪ loopSet M) ≤ P := by
      apply Subgroup.normalClosure_mono
      intro g hg
      rcases hg with hg | hg
      · exact Or.inl hg
      · exact Or.inr (List.mem_append.mpr (Or.inr hg))
    have hB : carriedNormal B.carrier B.inside b ≤ P := htail.trans hfinal
    have hhead : Subgroup.normalClosure
        (carriedLoops B.carrier B.inside b ∪ loopSet L) ≤ P := by
      apply Subgroup.normalClosure_le_normal
      intro g hg
      rcases hg with hg | hg
      · exact hB (Subgroup.subset_normalClosure hg)
      · exact Subgroup.subset_normalClosure
          (Or.inr (List.mem_append.mpr (Or.inl hg)))
    refine ⟨L ++ M, SupplementedTrace.cons hs hlen hsource hM, ?_⟩
    apply Subgroup.normalClosure_le_normal
    intro g hg
    exact hhead (hstep hg)

/-- The bound is on the actual original ambient group and on the complete
terminal. The original generating map pays for the final equality to top;
the mixed terminal is not assumed to remain a generator or contain b. -/
theorem terminal_normal_generation
    (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3)
    (C : MultiCoreIn U) (hC : IsConnected C.carrier)
    (b : U) (x : C.carrier) (p : Path b (ContinuousMap.inclusion C.inside x))
    (hsurj : Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion C.inside) x)) :
    ∃ (n : ℕ) (T : MultiCoreIn U) (L : List (FundamentalGroup U b)),
      ActualMixedTrace C T n ∧ SupplementedTrace b C T n L ∧
      BiIncompressible hdim T ∧ n + cost T ≤ cost C ∧
      L.length ≤ n ∧ L.length + cost T ≤ cost C ∧
      Subgroup.normalClosure (carriedLoops T.carrier T.inside b ∪ loopSet L) = ⊤ := by
  obtain ⟨n, T, htrace, hterminal, hcost⟩ :=
    MixedCoreSaturationCertified.original_frozen_goal U hU hdim C
  obtain ⟨L, hL, hbound⟩ := from_actual_trace b htrace
  have hlen := hL.length_le
  have hgen := carriedNormal_eq_top_of_surjective
    C.carrier hC C.inside b x p hsurj
  rw [hgen] at hbound
  exact ⟨n, T, L, htrace, hL, hterminal, hcost, hlen, by omega, top_unique hbound⟩

end RauzyN4.MixedTraceNormalReconstruction

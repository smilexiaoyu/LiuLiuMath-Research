import RauzyN4.ExteriorBoundaryComplexity

/-! One intrinsic boundary cost controls both actual compression directions.

This theorem applies to actual supplied mixed sequences. It does not assert
that arbitrary ambient kernel elements admit clean disks across a family of
different cores, and it does not identify a terminal core with a ball.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MixedCompressionTermination

open ActualBoundaryComplexityGoal ActualCompressionTermination
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An exterior step on the same finite-core state space used for interior
cuts, including possibly disconnected intermediate states. -/
def ActualExteriorFiniteStep (next current : FiniteCore (E := E)) : Prop :=
  IsCombinatorialManifoldWithBoundary 3 current.val ∧
    ∃ (D U : Set E) (r : (Fin 3 → ℝ) → E)
      (d : ExteriorHandleGoal.ActualExteriorHandleData current.val D U r)
      (c : ConnectedComponents (boundaryComplex 3 current.val).space)
      (hboundary : r '' stdSimplexBoundary 2 ⊆
        (connectedComponentComplex (boundaryComplex 3 current.val) c).space),
      ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic ∧ next.val = d.complex

def ActualMixedStep (next current : FiniteCore (E := E)) : Prop :=
  ActualEssentialStep next current ∨ ActualExteriorFiniteStep next current

theorem exterior_step_strict (hdim : Module.finrank ℝ E = 3)
    {next current : FiniteCore (E := E)} (h : ActualExteriorFiniteStep next current) :
    coreComplexity next < coreComplexity current := by
  obtain ⟨hN, D, U, r, d, c, hboundary, hnon, hnext⟩ := h
  have hlt := ExteriorBoundaryComplexity.actual_exterior_boundary_complexity_strict
    current.val hN hdim D U r d c hboundary hnon
  simpa only [coreComplexity, hnext] using hlt

theorem mixed_step_strict (hdim : Module.finrank ℝ E = 3)
    {next current : FiniteCore (E := E)} (h : ActualMixedStep next current) :
    coreComplexity next < coreComplexity current := by
  rcases h with h | h
  · exact ActualCompressionTermination.actual_step_strict hdim h
  · exact exterior_step_strict hdim h

theorem mixed_steps_wellFounded (hdim : Module.finrank ℝ E = 3) :
    WellFounded (ActualMixedStep (E := E)) := by
  apply Subrelation.wf (r := fun A B : FiniteCore (E := E) =>
    coreComplexity A < coreComplexity B) ?_ (measure (coreComplexity (E := E))).wf
  intro A B h
  exact mixed_step_strict hdim h

theorem mixed_steps_length_add_final_le_initial
    (hdim : Module.finrank ℝ E = 3) (states : ℕ → FiniteCore (E := E)) (n : ℕ)
    (h : ∀ i, i < n → ActualMixedStep (states (i + 1)) (states i)) :
    n + coreComplexity (states n) ≤ coreComplexity (states 0) := by
  revert h
  induction n with
  | zero => intro h; simp
  | succ n ih =>
    intro h
    have hprev : ∀ i, i < n → ActualMixedStep (states (i + 1)) (states i) :=
      fun i hi => h i (by omega)
    have hi := ih hprev
    have hlast := mixed_step_strict hdim (h n (by omega))
    omega

theorem no_infinite_actual_mixed_steps
    (hdim : Module.finrank ℝ E = 3) (states : ℕ → FiniteCore (E := E)) :
    ¬ ∀ i, ActualMixedStep (states (i + 1)) (states i) := by
  intro h
  have hb := mixed_steps_length_add_final_le_initial hdim states
    (coreComplexity (states 0) + 1) (fun i _ => h i)
  omega

end RauzyN4.MixedCompressionTermination

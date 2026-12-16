import RauzyN4.ActualBoundaryComplexity

/-! Termination for actual essential compression steps.

States are actual finite complexes. A step contains a genuine compression
record whose literal cut equals the next state, together with its actual
essential boundary circle. This file proves a bound for supplied actual step
sequences; it does not construct a terminal forest or identify a terminal
incompressible state with a ball.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualCompressionTermination

open ActualBoundaryComplexityGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- An actual finite core, with its actual carrier unchanged by packaging. -/
abbrev FiniteCore := {N : Geometry.SimplicialComplex ℝ E // N.faces.Finite}

instance coreFinite (C : FiniteCore (E := E)) : Finite C.val.faces := C.property.to_subtype

def coreComplexity (C : FiniteCore (E := E)) : ℕ := boundaryComplexity C.val

/-- The first argument is the new state. The step witnesses that its complex
is exactly the cut of the supplied actual compression of the old state. -/
def ActualEssentialStep (next current : FiniteCore (E := E)) : Prop :=
  IsCombinatorialManifoldWithBoundary 3 current.val ∧
    ∃ (D U : Set E) (r : (Fin 3 → ℝ) → E)
      (d : InteriorCompressionGoal.ActualInteriorCompressionData current.val D U r)
      (c : ConnectedComponents (boundaryComplex 3 current.val).space)
      (hboundary : r '' stdSimplexBoundary 2 ⊆
        (connectedComponentComplex (boundaryComplex 3 current.val) c).space),
      ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic ∧ next.val = d.cut

/-- The same actual record supplies the next state and the intrinsic descent. -/
theorem actual_step_strict (hdim : Module.finrank ℝ E = 3)
    {next current : FiniteCore (E := E)} (h : ActualEssentialStep next current) :
    coreComplexity next < coreComplexity current := by
  obtain ⟨hN, D, U, r, d, c, hboundary, hnon, hnext⟩ := h
  have hlt := ActualBoundaryComplexity.actual_boundary_complexity_strict
    current.val hN hdim D U r d c hboundary hnon
  simpa only [coreComplexity, hnext] using hlt

/-- Actual essential compression is well founded under the intrinsic cost
of all actual boundary components. -/
theorem actual_steps_wellFounded (hdim : Module.finrank ℝ E = 3) :
    WellFounded (ActualEssentialStep (E := E)) := by
  apply Subrelation.wf (r := fun A B : FiniteCore (E := E) =>
    coreComplexity A < coreComplexity B) ?_ (measure (coreComplexity (E := E))).wf
  intro A B h
  exact actual_step_strict hdim h

/-- The length of a supplied actual chain plus its final intrinsic cost is
bounded by the initial intrinsic cost. No artificial weight sequence occurs. -/
theorem actual_steps_length_add_final_le_initial
    (hdim : Module.finrank ℝ E = 3)
    (states : ℕ → FiniteCore (E := E)) (n : ℕ)
    (h : ∀ i, i < n → ActualEssentialStep (states (i + 1)) (states i)) :
    n + coreComplexity (states n) ≤ coreComplexity (states 0) := by
  revert h
  induction n with
  | zero =>
    intro h
    simp
  | succ n ih =>
    intro h
    have hprev : ∀ i, i < n → ActualEssentialStep (states (i + 1)) (states i) :=
      fun i hi => h i (by omega)
    have hi := ih hprev
    have hlast := actual_step_strict hdim (h n (by omega))
    omega

/-- An infinite sequence of these actual essential steps cannot exist. -/
theorem no_infinite_actual_essential_steps
    (hdim : Module.finrank ℝ E = 3) (states : ℕ → FiniteCore (E := E)) :
    ¬ ∀ i, ActualEssentialStep (states (i + 1)) (states i) := by
  intro h
  have hbound := actual_steps_length_add_final_le_initial hdim states
    (coreComplexity (states 0) + 1) (fun i _ => h i)
  omega

/-- Every individual state's cost bounds the number of subsequent actual
essential steps in any supplied finite continuation. -/
theorem actual_steps_length_le_initial
    (hdim : Module.finrank ℝ E = 3)
    (states : ℕ → FiniteCore (E := E)) (n : ℕ)
    (h : ∀ i, i < n → ActualEssentialStep (states (i + 1)) (states i)) :
    n ≤ coreComplexity (states 0) := by
  have hbound := actual_steps_length_add_final_le_initial hdim states n h
  omega

end RauzyN4.ActualCompressionTermination

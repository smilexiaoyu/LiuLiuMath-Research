import RauzyN4.FrozenGeneratorTerminalForestGoal
import RauzyN4.GeneratorCoreTerminalForest
import RauzyN4.ActualCoreComponents
import RauzyN4.ForestLeafDisjointness

/-! Constructed actual terminal compression forests at the original n4 entry.
The original generator core and the same captured target/anchor supply both
termination and full terminal-source generation. No finite trace is assumed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TerminalForestCertified

open RelativeSurfaceGeometry OrdinaryPLCore GeneratorCoreAmbientBridge
open TerminalForestGoal ForestSourceGoal GeneratorTerminalForestGoal
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
set_option autoImplicit false
set_option Elab.async false

/-- Each already accepted original generator core supplies an actual finite
terminal forest generating the whole original ambient fundamental group. -/
theorem every_generator_core_terminal_forest : EveryGeneratorCoreTerminalForestGoal := by
  intro U b C x
  exact GeneratorCoreTerminalForest.generator_core_terminal_forest C x

/-- At every original boundary point, on either side and at every positive
scale, construct the captured domain, the same generator core, and a complete
actual terminal forest with all component images and all handle loops retained. -/
theorem original_both_sides_terminal_forest : OriginalBothSidesTerminalForestGoal := by
  intro central hc inside p hp ε hε
  obtain ⟨q, A, a, δ, hδ, hA, ha, hcap, hsmall, hC⟩ :=
    original_both_sides_generator_core central hc inside p hp ε hε
  obtain ⟨C⟩ := hC
  refine ⟨q, A, a, δ, hδ, hA, ha, hcap, hsmall, C, ?_⟩
  intro x
  exact GeneratorCoreTerminalForest.generator_core_terminal_forest C x

/-- Both independently frozen original-object targets are consumed unchanged. -/
theorem original_frozen_goal : FrozenGeneratorTerminalForestGoal :=
  ⟨every_generator_core_terminal_forest, original_both_sides_terminal_forest⟩

end RauzyN4.TerminalForestCertified

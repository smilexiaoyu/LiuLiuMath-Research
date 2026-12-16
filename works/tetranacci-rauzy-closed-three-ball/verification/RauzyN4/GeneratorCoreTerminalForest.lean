import RauzyN4.FrozenGeneratorTerminalForestGoal
import RauzyN4.ForestSourceInvariant

/-! Constructed terminal compression forests for the ORIGINAL n4 generator core.

Initial full generation and the original anchor paths were proved in the
accepted parent. The complete geometric/source forest is now constructed;
the caller supplies no tree, finite trace, terminal decomposition or new
ambient-surjectivity hypothesis.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.GeneratorCoreTerminalForest

open RelativeSurfaceGeometry OrdinaryPLCore GeneratorCoreAmbientBridge
open TerminalForestGoal ForestSourceGoal GeneratorTerminalForestGoal
open ActualFiniteCompressionChain FiniteSourceReplacement ForestSourceInvariant
set_option autoImplicit false
set_option Elab.async false

variable {U : Set stablePlane} {b : U}

local instance coreFinite (C : GeneratorCore U b) : Finite C.complex.faces :=
  C.finite_faces.to_subtype

/-- Every complete actual forest of this core retains the entire original
target group, including all actual terminal pieces and all recorded loops. -/
theorem generator_core_terminal_invariant (C : GeneratorCore U b) (x : C.complex.space)
    (F : TerminalSourceForest (generatorCorePiece C) (coreToOriginal C) x
      (originalAnchorPath C x)) :
    generated (entrySources F.entries) = ⊤ ∧
    generated (componentSources F.entries ++ loopSources (retainedLoops F.entries)) = ⊤ := by
  have hinit : generated [basedSource (coreToOriginal C) x (originalAnchorPath C x)] = ⊤ :=
    basedSource_generated_eq_top (coreToOriginal C) x (originalAnchorPath C x)
      (original_generates_at C x)
  exact ⟨F.trace.generated_eq_top hinit, terminal_sources_generate F hinit⟩

/-- A complete terminal forest is constructed from the original core alone.
Its finite bound, exact actual leaves, literal maps, retained loops and source
trace are all in the output record. -/
theorem generator_core_terminal_forest (C : GeneratorCore U b) (x : C.complex.space) :
    GeneratorTerminalOutput C x := by
  obtain ⟨F⟩ := exists_terminal_source_forest
    (E := R3Coordinates) (by simp [R3Coordinates])
    (generatorCorePiece C) (coreToOriginal C) x (originalAnchorPath C x)
  exact ⟨F, generator_core_terminal_invariant C x F⟩

/-- Every recorded leaf map is the actual chart inverse into the ORIGINAL U,
on that leaf's literal geometric carrier. -/
theorem generator_core_terminal_leaf_map (C : GeneratorCore U b) (x : C.complex.space)
    (F : TerminalSourceForest (generatorCorePiece C) (coreToOriginal C) x
      (originalAnchorPath C x))
    (B : BasedPiece (E := R3Coordinates) U b) (hB : SourceEntry.component B ∈ F.entries)
    (y : B.piece.complex.space) :
    (B.map y).val = stableChart.symm y.val := by
  obtain ⟨hsub, hmap⟩ := decoration_maps_literal F.decoration B hB
  calc
    (B.map y).val = (coreToOriginal C ⟨y.val, hsub y.property⟩).val :=
      congrArg Subtype.val (hmap y)
    _ = stableChart.symm y.val := rfl

/-- Killing all terminal component images still leaves every retained handle
loop. Their closure is exactly the original target group. -/
theorem generator_core_terminal_loop_closure (C : GeneratorCore U b) (x : C.complex.space)
    (F : TerminalSourceForest (generatorCorePiece C) (coreToOriginal C) x
      (originalAnchorPath C x))
    (hcomponents : ∀ s ∈ componentSources F.entries,
      s ⊆ ({1} : Set (FundamentalGroup U b))) :
    Subgroup.closure {γ | γ ∈ retainedLoops F.entries} = ⊤ := by
  have hgen := (generator_core_terminal_invariant C x F).2
  rw [generated_components_and_loops _ _ hcomponents] at hgen
  exact hgen

/-- Triviality needs every terminal source, including every handle loop, to
be killed. Boundary incompressibility by itself is not this hypothesis. -/
theorem generator_core_terminal_trivial (C : GeneratorCore U b) (x : C.complex.space)
    (F : TerminalSourceForest (generatorCorePiece C) (coreToOriginal C) x
      (originalAnchorPath C x))
    (hkill : ∀ s ∈ entrySources F.entries, s ⊆ ({1} : Set (FundamentalGroup U b))) :
    Subsingleton (FundamentalGroup U b) := by
  apply F.trace.trivial_target _ hkill
  exact basedSource_generated_eq_top (coreToOriginal C) x (originalAnchorPath C x)
    (original_generates_at C x)

end RauzyN4.GeneratorCoreTerminalForest

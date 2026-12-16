import RauzyN4.FrozenForestSourceGoal
import RauzyN4.GeneratorCoreAmbientBridge

/-! Independent original-n4 target for constructed terminal compression forests.

The input is the already accepted actual generator core in its original captured
open domain, with its original fixed anchor. The complete actual tree, literal
leaf maps, retained handle loops, finite trace and full original generation
are all output. The original both-sides/all-scales statement is frozen here too.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.GeneratorTerminalForestGoal

open RelativeSurfaceGeometry OrdinaryPLCore GeneratorCoreAmbientBridge
open TerminalForestGoal ForestSourceGoal FiniteSourceReplacement
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture
set_option autoImplicit false
set_option Elab.async false

/-- The SAME accepted original generator core, without retriangulation or a
replacement ambient target. -/
def generatorCorePiece {U : Set stablePlane} {b : U}
    (C : GeneratorCore U b) : CorePiece (E := R3Coordinates) where
  complex := C.complex
  finite_faces := C.finite_faces
  manifold := C.manifold
  connected := coordinate_connected C

/-- A constructed actual source forest at the ORIGINAL anchor. Its internal
record includes the full geometric derivation, literal-source decoration,
all-terminal conclusion, exact compression trace, and global complexity bound. -/
def GeneratorTerminalOutput {U : Set stablePlane} {b : U}
    (C : GeneratorCore U b) (x : C.complex.space) : Prop :=
  ∃ F : TerminalSourceForest (generatorCorePiece C) (coreToOriginal C) x
      (originalAnchorPath C x),
    generated (entrySources F.entries) = ⊤ ∧
    generated (componentSources F.entries ++ loopSources (retainedLoops F.entries)) = ⊤

/-- This quantifies over an actual core, never over a supplied finite trace. -/
def EveryGeneratorCoreTerminalForestGoal : Prop :=
  ∀ (U : Set stablePlane) (b : U) (C : GeneratorCore U b)
    (x : C.complex.space), GeneratorTerminalOutput C x

/-- The original boundary, both sides, and every positive requested scale. -/
def OriginalBothSidesTerminalForestGoal : Prop :=
  ∀ (central : Z4), IsA3 central → ∀ (inside : Bool)
    (p : stablePlane), p ∈ frontier (planeTranslate central) →
    ∀ (ε : ℝ), 0 < ε →
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ),
      0 < δ ∧ (∀ c ∈ A, GlobalStops q c) ∧
      ∃ ha : a ∈ interior (carrier A),
        side central inside ∩ Metric.ball p δ ⊆
          pathComponentIn (interior (carrier A)) a ∧
        pathComponentIn (interior (carrier A)) a ⊆
          side central inside ∩ Metric.ball p ε ∧
        ∃ C : GeneratorCore (pathComponentIn (interior (carrier A)) a)
            ⟨a, mem_pathComponentIn_self ha⟩,
          ∀ x : C.complex.space, GeneratorTerminalOutput C x

def FrozenGeneratorTerminalForestGoal : Prop :=
  EveryGeneratorCoreTerminalForestGoal ∧ OriginalBothSidesTerminalForestGoal

end RauzyN4.GeneratorTerminalForestGoal

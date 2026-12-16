import RauzyN4.FrozenEssentialDiskGoal
import RauzyN4.FrozenBoundarySurgeryGoal
import RauzyN4.FrozenActualBoundaryComplexityGoal

/-! An independent combined target. The original boundary inclusion produces
one essential disk and one actual cut. Reconstruction, ambient image equations,
full boundary surgery and intrinsic complexity decrease must all concern that
same witness. None of these conclusions is supplied as an input. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CompressionProgressGoal

open EssentialDiskGoal InteriorCompressionGoal HandleReconstructionGoal
open AmbientCompressionGoal BoundarySurgeryGoal ActualBoundaryComplexityGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

def CompressionProgressOutput
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (U : Set E) (hNU : N.space ⊆ U) : Prop :=
  ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
    IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
    D ⊆ N.space ∧ D ∩ frontier N.space = r '' stdSimplexBoundary 2 ∧
    ∃ hboundary : r '' stdSimplexBoundary 2 ⊆
        (connectedComponentComplex (boundaryComplex 3 N) c).space,
      ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic ∧
      ∃ d : ActualInteriorCompressionData N D U r,
        SeparatingConclusion d ∧ NonseparatingConclusion d ∧
        SeparatingAmbientConclusion d hNU ∧ NonseparatingAmbientConclusion d hNU ∧
        WholeBoundarySplitConclusion d ∧
        frontier d.cut.space = allOtherBoundaryComponents c ∪ actualReplacement d c ∧
        Disjoint (allOtherBoundaryComponents c) (actualReplacement d c) ∧
        (ConnectedCappingConclusion d c ∨ SeparatingCappingConclusion d c) ∧
        (letI : Finite d.cut.faces := d.finite_faces.to_subtype
         boundaryComplexity d.cut < boundaryComplexity N)

def FrozenCompressionProgressGoal : Prop :=
  ∀ (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces],
    IsCombinatorialManifoldWithBoundary 3 N → IsConnected N.space →
    Module.finrank ℝ E = 3 →
    ∀ (c : ConnectedComponents (boundaryComplex 3 N).space)
      (x : (connectedComponentComplex (boundaryComplex 3 N) c).space),
      ¬ Function.Injective (FundamentalGroup.map (boundaryComponentInclusion N c) x) →
      ∀ (U : Set E), IsOpen U → ∀ hNU : N.space ⊆ U,
        CompressionProgressOutput N c U hNU

end RauzyN4.CompressionProgressGoal

import RauzyN4.FrozenAmbientCompressionGoal

/-! Independent actual-boundary compression target.

The sole obstruction supplied by the caller is noninjectivity of the literal
map from one actual boundary component into the same original core. No disk,
orientation, thickening, cut, reconstruction or ambient image conclusion is an
input. All output geometry remains inside that same N and the original U.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.EssentialDiskGoal

open InteriorCompressionGoal HandleReconstructionGoal AmbientCompressionGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The actual boundary-component inclusion, with no choice of comparison map. -/
def boundaryComponentInclusion
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (c : ConnectedComponents (boundaryComplex 3 N).space) :
    C((connectedComponentComplex (boundaryComplex 3 N) c).space, N.space) := by
  letI : Finite (boundaryComplex 3 N).faces :=
    (boundaryComplex_faces_finite 3 N).to_subtype
  exact ContinuousMap.inclusion (fun x hx => boundaryComplex_space_subset 3 N
    ((iUnion_connectedComponentComplex_space (boundaryComplex 3 N)).subset
      (mem_iUnion.mpr ⟨c, hx⟩)))

/-- An actual essential proper disk, followed by its actual compression and
both source-preserving reconstruction and original ambient-image equations. -/
def EssentialCompressionOutput
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (U : Set E) (hNU : N.space ⊆ U) : Prop :=
  ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
    IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
    D ⊆ N.space ∧
    D ∩ frontier N.space = r '' stdSimplexBoundary 2 ∧
    ∃ hboundary : r '' stdSimplexBoundary 2 ⊆
        (connectedComponentComplex (boundaryComplex 3 N) c).space,
      ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic ∧
      ∃ d : ActualInteriorCompressionData N D U r,
        SeparatingConclusion d ∧ NonseparatingConclusion d ∧
        SeparatingAmbientConclusion d hNU ∧ NonseparatingAmbientConclusion d hNU

/-- Frozen independently of the disk producer. Noninjectivity is required at
an actual point of the actual boundary component and for its literal inclusion. -/
def FrozenEssentialDiskGoal : Prop :=
  ∀ (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces],
    IsCombinatorialManifoldWithBoundary 3 N → IsConnected N.space →
    Module.finrank ℝ E = 3 →
    ∀ (c : ConnectedComponents (boundaryComplex 3 N).space)
      (x : (connectedComponentComplex (boundaryComplex 3 N) c).space),
      ¬ Function.Injective (FundamentalGroup.map (boundaryComponentInclusion N c) x) →
      ∀ (U : Set E) (hU : IsOpen U) (hNU : N.space ⊆ U),
        EssentialCompressionOutput N c U hNU

end RauzyN4.EssentialDiskGoal

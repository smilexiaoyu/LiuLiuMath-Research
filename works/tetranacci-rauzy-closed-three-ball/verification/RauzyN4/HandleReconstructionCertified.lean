import RauzyN4.ActualSeparatingReconstruction
import RauzyN4.ActualNonseparatingHandle

/-! Source-preserving reconstruction from the actual interior compression.
The frozen target is consumed unchanged. A final theorem starts with the
original proper disk and constructs both the cut and its reconstruction. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.HandleReconstructionCertified

open HandleReconstructionGoal ExteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
variable {D U : Set E} {r : (Fin 3 → ℝ) → E}

/-- At each original cut basepoint, the literal inclusion and one loop
constructed from the actual handle generate the whole original core group. -/
theorem nonseparating_conclusion
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) :
    NonseparatingConclusion d := by
  intro hconn b
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  letI : LocallyPathConnectedSpace d.cut.space :=
    InteriorHandlePi1.locallyPathConnectedSpace_finite_complex d.cut
  letI : ConnectedSpace d.cut.space := isConnected_iff_connectedSpace.mp hconn
  letI : PathConnectedSpace d.cut.space :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  let c := TwoEndedPrismCover.actualTwoEndedCover
    (simplexPrismHomeomorph d.prism_homeomorph)
    d.cut_compact.isClosed d.ball_isPLBall.isPolyhedron.isCompact.isClosed
    d.restoration (InteriorHandlePi1.simplexPrism_mem_cut_iff
      d.prism_homeomorph d.intersection_eq)
  exact ActualNonseparatingHandle.exists_original_inclusion_and_one_loop_generation
    c d.cut_in_core b

/-- Exactly the precompiled original-map goal, with no cover or group
generation hypothesis supplied by the caller. -/
theorem original_frozen_goal : FrozenHandleReconstructionGoal (E := E) := by
  intro N instN hNc D U r d
  exact ⟨ActualSeparatingReconstruction.separating_conclusion hNc d,
    nonseparating_conclusion d⟩

/-- Original proper-disk inputs produce a genuine cut together with both
source-preserving reconstruction conclusions. Thus the new theorem does not
require the user to supply an abstract handle decomposition. -/
theorem actual_interior_compression_with_reconstruction
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNc : IsConnected N.space)
    (hdim : Module.finrank ℝ E = 3)
    (c : ConnectedComponents (boundaryComplex 3 N).space)
    (D U : Set E) (r : (Fin 3 → ℝ) → E)
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDN : D ⊆ N.space)
    (hDfront : D ∩ frontier N.space = r '' stdSimplexBoundary 2)
    (hboundary : r '' stdSimplexBoundary 2 ⊆
      (connectedComponentComplex (boundaryComplex 3 N) c).space)
    (hU : IsOpen U) (hNU : N.space ⊆ U) :
    ∃ d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r,
      SeparatingConclusion d ∧ NonseparatingConclusion d := by
  obtain ⟨d⟩ := InteriorCompressionCertified.actual_interior_compression
    N hN hNc hdim c D U r hr hDN hDfront hboundary hU hNU
  exact ⟨d, original_frozen_goal N hNc D U r d⟩

end RauzyN4.HandleReconstructionCertified

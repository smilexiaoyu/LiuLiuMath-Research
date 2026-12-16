import RauzyN4.FrozenEssentialDiskGoal

/-! Independently stated intrinsic all-boundary complexity target.
Every actual connected component of the actual boundary contributes its
squared first Betti number. No chosen enumeration or component matching is
an input to the target. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualBoundaryComplexityGoal

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The intrinsic sum over all actual connected components of a finite
polyhedron. The definition does not use any compression-specific labeling. -/
def componentComplexity (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] : ℕ :=
  letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  letI : Fintype (ConnectedComponents K.space) := Fintype.ofFinite _
  ∑ c : ConnectedComponents K.space,
    DifferentialGeometry.Homology.bettiOne (connectedComponentComplex K c).space *
      DifferentialGeometry.Homology.bettiOne (connectedComponentComplex K c).space

/-- All components of the actual three-dimensional boundary are retained. -/
def boundaryComplexity (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces] : ℕ :=
  letI : Finite (boundaryComplex 3 N).faces := (boundaryComplex_faces_finite 3 N).to_subtype
  componentComplexity (boundaryComplex 3 N)

def FrozenActualBoundaryComplexityGoal : Prop :=
  ∀ (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces],
    IsCombinatorialManifoldWithBoundary 3 N → Module.finrank ℝ E = 3 →
    ∀ (D U : Set E) (r : (Fin 3 → ℝ) → E)
      (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
      (c : ConnectedComponents (boundaryComplex 3 N).space)
      (hboundary : r '' stdSimplexBoundary 2 ⊆
        (connectedComponentComplex (boundaryComplex 3 N) c).space),
      ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic →
      letI : Finite d.cut.faces := d.finite_faces.to_subtype
      boundaryComplexity d.cut < boundaryComplexity N

end RauzyN4.ActualBoundaryComplexityGoal

import RauzyN4.HandleReconstructionCertified

/-! Independent goal for the entire actual boundary of the previously
accepted interior compression.  Neither a boundary split, a triangulated cap
replacement, a connectivity branch, nor Betti decrease is an input. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BoundarySurgeryGoal

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
    {D U : Set E} {r : (Fin 3 → ℝ) → E}

def actualCap (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (t : ℝ) : Set E := d.prism '' (stdSimplex ℝ (Fin 3) ×ˢ {t})

def actualReplacement (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c : ConnectedComponents (boundaryComplex 3 N).space) : Set E :=
  closure ((connectedComponentComplex (boundaryComplex 3 N) c).space \ d.wall) ∪
    actualCap d (-1) ∪ actualCap d 1

def allOtherBoundaryComponents (c : ConnectedComponents (boundaryComplex 3 N).space) : Set E :=
  ⋃ j : {j : ConnectedComponents (boundaryComplex 3 N).space // j ≠ c},
    (connectedComponentComplex (boundaryComplex 3 N) j.val).space

def WholeBoundarySplitConclusion
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) : Prop :=
  ∃ (source split result : Geometry.SimplicialComplex ℝ E)
    (hsourcefin : source.faces.Finite) (hsplitfin : split.faces.Finite)
    (hresultfin : result.faces.Finite),
    letI := hsourcefin.to_subtype
    letI := hsplitfin.to_subtype
    letI := hresultfin.to_subtype
    IsSubdivision source (boundaryComplex 3 N) ∧
    IsCombinatorialManifold 2 source ∧
    IsCombinatorialManifoldWithBoundary 2 split ∧
    IsCombinatorialManifold 2 result ∧
    source.space = frontier N.space ∧
    split.space = closure (frontier N.space \ d.wall) ∧
    result.space = frontier d.cut.space ∧
    Nonempty (SurfaceSplitAndCap source split result)

def ConnectedCappingConclusion
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c : ConnectedComponents (boundaryComplex 3 N).space) : Prop :=
  ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
    letI := hPfin.to_subtype
    IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧ IsOrientable 2 P ∧
    P.space = actualReplacement d c ∧
    DifferentialGeometry.Homology.bettiOne P.space + 2 =
      DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space ∧
    DifferentialGeometry.Homology.bettiOne P.space * DifferentialGeometry.Homology.bettiOne P.space <
      DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space *
        DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space

def SeparatingCappingConclusion
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c : ConnectedComponents (boundaryComplex 3 N).space) : Prop :=
  ∃ (P Q : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite) (hQfin : Q.faces.Finite),
    letI := hPfin.to_subtype
    letI := hQfin.to_subtype
    IsCombinatorialManifold 2 P ∧ IsCombinatorialManifold 2 Q ∧
    IsConnected P.space ∧ IsConnected Q.space ∧ IsOrientable 2 P ∧ IsOrientable 2 Q ∧
    ¬ IsPLSphere 2 P.space ∧ ¬ IsPLSphere 2 Q.space ∧ Disjoint P.space Q.space ∧
    P.space ∪ Q.space = actualReplacement d c ∧
    DifferentialGeometry.Homology.bettiOne P.space + DifferentialGeometry.Homology.bettiOne Q.space =
      DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space ∧
    0 < DifferentialGeometry.Homology.bettiOne P.space ∧ 0 < DifferentialGeometry.Homology.bettiOne Q.space ∧
    DifferentialGeometry.Homology.bettiOne P.space * DifferentialGeometry.Homology.bettiOne P.space +
      DifferentialGeometry.Homology.bettiOne Q.space * DifferentialGeometry.Homology.bettiOne Q.space <
      DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space *
        DifferentialGeometry.Homology.bettiOne (connectedComponentComplex (boundaryComplex 3 N) c).space

def FrozenBoundarySurgeryGoal : Prop :=
  ∀ (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces],
    IsCombinatorialManifoldWithBoundary 3 N → Module.finrank ℝ E = 3 →
    ∀ (D U : Set E) (r : (Fin 3 → ℝ) → E)
      (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
      (c : ConnectedComponents (boundaryComplex 3 N).space)
      (hboundary : r '' stdSimplexBoundary 2 ⊆
        (connectedComponentComplex (boundaryComplex 3 N) c).space),
    ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
      C(r '' stdSimplexBoundary 2,
        (connectedComponentComplex (boundaryComplex 3 N) c).space)).Nullhomotopic →
    WholeBoundarySplitConclusion d ∧
    frontier d.cut.space = allOtherBoundaryComponents c ∪ actualReplacement d c ∧
    Disjoint (allOtherBoundaryComponents c) (actualReplacement d c) ∧
    (ConnectedCappingConclusion d c ∨ SeparatingCappingConclusion d c)

end RauzyN4.BoundarySurgeryGoal

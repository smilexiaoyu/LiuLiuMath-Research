import RauzyN4.CompressionProgressCertified

/-! Independent target for every actual three-dimensional core component.
The component boundary identification and cost additivity are conclusions.
No chosen boundary partition, weight list, or cost equality is an input. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CoreComponentGoal

open ActualBoundaryComplexityGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

def CoreComponentConclusion (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] : Prop :=
  letI : Finite (ConnectedComponents K.space) := finite_connectedComponents_space K
  letI : Fintype (ConnectedComponents K.space) := Fintype.ofFinite _
  letI (c : ConnectedComponents K.space) : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  (∀ c : ConnectedComponents K.space,
    (connectedComponentComplex K c).faces.Finite ∧
    IsConnected (connectedComponentComplex K c).space ∧
    IsCombinatorialManifoldWithBoundary 3 (connectedComponentComplex K c) ∧
    (boundaryComplex 3 (connectedComponentComplex K c)).space =
      (boundaryComplex 3 K).space ∩ (connectedComponentComplex K c).space) ∧
  (⋃ c : ConnectedComponents K.space,
    (boundaryComplex 3 (connectedComponentComplex K c)).space) =
      (boundaryComplex 3 K).space ∧
  (Pairwise fun c d : ConnectedComponents K.space =>
    Disjoint (boundaryComplex 3 (connectedComponentComplex K c)).space
      (boundaryComplex 3 (connectedComponentComplex K d)).space) ∧
  (∑ c : ConnectedComponents K.space, boundaryComplexity (connectedComponentComplex K c)) =
    boundaryComplexity K ∧
  (IsConnected K.space → ∀ c : ConnectedComponents K.space,
    boundaryComplexity (connectedComponentComplex K c) = boundaryComplexity K) ∧
  (∀ c₀ c₁ : ConnectedComponents K.space, c₀ ≠ c₁ →
    (∀ c : ConnectedComponents K.space, c = c₀ ∨ c = c₁) →
    boundaryComplexity K = boundaryComplexity (connectedComponentComplex K c₀) +
      boundaryComplexity (connectedComponentComplex K c₁))

def FrozenCoreComponentGoal : Prop :=
  ∀ (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces],
    IsCombinatorialManifoldWithBoundary 3 K → CoreComponentConclusion K

end RauzyN4.CoreComponentGoal

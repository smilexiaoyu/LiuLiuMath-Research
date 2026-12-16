import RauzyN4.CompressionProgressCertified

/-! Independent target for a complete finite actual compression forest.

The derivation records each real compression and every child of its actual
cut. A terminal leaf means that every literal boundary-to-core inclusion is
injective on fundamental groups. The theorem target constructs the tree;
neither a finite tree nor a finite source trace is supplied as an input.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TerminalForestGoal

open EssentialDiskGoal InteriorCompressionGoal ExteriorHandlePi1 ActualBoundaryComplexityGoal
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- A live forest piece is an actual finite connected three-manifold. -/
structure CorePiece where
  complex : Geometry.SimplicialComplex ℝ E
  finite_faces : complex.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 3 complex
  connected : IsConnected complex.space

instance corePieceFinite (P : CorePiece (E := E)) : Finite P.complex.faces :=
  P.finite_faces.to_subtype

def BoundaryInjective (P : CorePiece (E := E)) : Prop :=
  ∀ (c : ConnectedComponents (boundaryComplex 3 P.complex).space)
    (x : (connectedComponentComplex (boundaryComplex 3 P.complex) c).space),
    Function.Injective (FundamentalGroup.map (boundaryComponentInclusion P.complex c) x)

def pieceComplexity (P : CorePiece (E := E)) : ℕ := boundaryComplexity P.complex

def forestComplexity (L : List (CorePiece (E := E))) : ℕ :=
  (L.map pieceComplexity).sum

/-- The actual proper essential disk and the same actual cut record. The
auxiliary open workspace is universal; all balls and children lie in the
parent core by the recorded literal inclusions, and hence in its original
ambient target under any previously recorded map. -/
structure EssentialCut (P : CorePiece (E := E)) where
  disk : Set E
  param : (Fin 3 → ℝ) → E
  param_homeomorph : IsPLHomeomorphOn param (stdSimplex ℝ (Fin 3)) disk
  disk_in_core : disk ⊆ P.complex.space
  proper : disk ∩ frontier P.complex.space = param '' stdSimplexBoundary 2
  boundary_component : ConnectedComponents (boundaryComplex 3 P.complex).space
  boundary_in_component : param '' stdSimplexBoundary 2 ⊆
    (connectedComponentComplex (boundaryComplex 3 P.complex) boundary_component).space
  essential : ¬ (ContinuousMap.inclusion boundary_in_component).Nullhomotopic
  data : ActualInteriorCompressionData P.complex disk Set.univ param

def cutPiece {P : CorePiece (E := E)} (w : EssentialCut P)
    (hconn : IsConnected w.data.cut.space) : CorePiece (E := E) where
  complex := w.data.cut
  finite_faces := w.data.finite_faces
  manifold := w.data.manifold
  connected := hconn

def componentPiece {P : CorePiece (E := E)} (w : EssentialCut P)
    (c : ConnectedComponents w.data.cut.space) : CorePiece (E := E) := by
  letI : Finite w.data.cut.faces := w.data.finite_faces.to_subtype
  exact {
    complex := connectedComponentComplex w.data.cut c
    finite_faces := connectedComponentComplex_faces_finite w.data.cut c
    manifold := w.data.manifold.connectedComponentComplex c
    connected := isConnected_connectedComponentComplex_space w.data.cut c }

/-- An indexed actual derivation. The separating constructor retains BOTH
actual three-dimensional children and an exhaustive component classification.
The recorded normalized cap memberships are exactly the accepted source-map
reconstruction inputs, so another module can decorate this tree without
inventing a connector, ambient map, or source equality. -/
inductive CompressionTree : CorePiece (E := E) → ℕ → List (CorePiece (E := E)) → Prop
  | terminal (P : CorePiece (E := E)) (h : BoundaryInjective P) :
      CompressionTree P 0 [P]
  | nonseparating {P : CorePiece (E := E)} (w : EssentialCut P)
      (hconn : IsConnected w.data.cut.space) {n : ℕ} {leaves : List (CorePiece (E := E))}
      (child : CompressionTree (cutPiece w hconn) n leaves) :
      CompressionTree P (n + 1) leaves
  | separating {P : CorePiece (E := E)} (w : EssentialCut P)
      (c₀ c₁ : ConnectedComponents w.data.cut.space) (hne : c₀ ≠ c₁)
      (h₀ : ∀ b : CoreBall,
        (simplexPrismHomeomorph w.data.prism_homeomorph (0, b) : E) ∈
          (connectedComponentComplex w.data.cut c₀).space)
      (h₁ : ∀ b : CoreBall,
        (simplexPrismHomeomorph w.data.prism_homeomorph (1, b) : E) ∈
          (connectedComponentComplex w.data.cut c₁).space)
      (all_components : ∀ c : ConnectedComponents w.data.cut.space, c = c₀ ∨ c = c₁)
      {n₀ n₁ : ℕ} {leftLeaves rightLeaves : List (CorePiece (E := E))}
      (left : CompressionTree (componentPiece w c₀) n₀ leftLeaves)
      (right : CompressionTree (componentPiece w c₁) n₁ rightLeaves) :
      CompressionTree P (n₀ + n₁ + 1) (leftLeaves ++ rightLeaves)

/-- Existence, terminal incompressibility, retention of real descendants and
the global step-count bound are outputs. A tree is never an input premise. -/
def FrozenTerminalForestGoal : Prop :=
  Module.finrank ℝ E = 3 →
  ∀ P : CorePiece (E := E),
    ∃ (n : ℕ) (leaves : List (CorePiece (E := E))),
      CompressionTree P n leaves ∧ leaves ≠ [] ∧
      (∀ Q ∈ leaves, BoundaryInjective Q) ∧
      (∀ Q ∈ leaves, Q.complex.space ⊆ P.complex.space) ∧
      n + forestComplexity leaves ≤ pieceComplexity P

end RauzyN4.TerminalForestGoal

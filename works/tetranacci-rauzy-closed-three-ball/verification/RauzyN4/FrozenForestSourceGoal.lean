import RauzyN4.FrozenTerminalForestGoal

/-! Independent target for the sources of a constructed actual terminal forest.

The entries retain actual pieces, literal composed maps, basepoints, target
paths and transported handle loops. The inductive decoration records the real
cut at every node; an arbitrary list of generating sets cannot satisfy it.
Neither a geometric tree nor an algebraic trace is an input to the target.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ForestSourceGoal

open TerminalForestGoal HandleReconstructionGoal ExteriorHandlePi1
open ActualFiniteCompressionChain FiniteSourceReplacement
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {X : Type} [TopologicalSpace X] {z : X}

/-- A terminal component's actual map and its connector to the fixed target
anchor are retained as mathematical data. -/
structure BasedPiece (X : Type) [TopologicalSpace X] (z : X) where
  piece : CorePiece (E := E)
  map : C(piece.complex.space, X)
  point : piece.complex.space
  anchor : Path z (map point)

def BasedPiece.source (P : BasedPiece (E := E) X z) : Set (FundamentalGroup X z) :=
  basedSource P.map P.point P.anchor

/-- The chronological record interleaves actual component sources and every
retained handle loop. Separating recursion never drops either child. -/
inductive SourceEntry (X : Type) [TopologicalSpace X] (z : X)
  | component (P : BasedPiece (E := E) X z)
  | handle (loop : FundamentalGroup X z)

def SourceEntry.source : SourceEntry (E := E) X z → Set (FundamentalGroup X z)
  | .component P => P.source
  | .handle γ => {γ}

def entrySources (entries : List (SourceEntry (E := E) X z)) :
    List (Set (FundamentalGroup X z)) := entries.map SourceEntry.source

def componentPieces : List (SourceEntry (E := E) X z) → List (CorePiece (E := E))
  | [] => []
  | .component P :: rest => P.piece :: componentPieces rest
  | .handle _ :: rest => componentPieces rest

def componentSources : List (SourceEntry (E := E) X z) →
    List (Set (FundamentalGroup X z))
  | [] => []
  | .component P :: rest => P.source :: componentSources rest
  | .handle _ :: rest => componentSources rest

def retainedLoops : List (SourceEntry (E := E) X z) → List (FundamentalGroup X z)
  | [] => []
  | .component _ :: rest => retainedLoops rest
  | .handle γ :: rest => γ :: retainedLoops rest

def transportedHandleLoop {P : CorePiece (E := E)} (w : EssentialCut P)
    (f : C(P.complex.space, X)) (b : w.data.cut.space)
    (β : Path z (f (cutInclusion w.data b)))
    (ξ : FundamentalGroup P.complex.space (cutInclusion w.data b)) :
    FundamentalGroup X z :=
  fundamentalGroupChangeBasepoint β (FundamentalGroup.map f (cutInclusion w.data b) ξ)

/-- Actual source provenance. Each child map is the literal parent map
composed with that same cut's inclusion. A nonseparating node records its
actual core loop and its transported singleton; a separating node records
both actual children and the connector used in their source equation.

The local replacement certificates occur in this OUTPUT derivation. The
existence theorem must construct them from the accepted actual reconstruction;
no source equation is a hypothesis of the frozen goal. -/
inductive SourceDecoration :
    (P : CorePiece (E := E)) → (f : C(P.complex.space, X)) →
    (x : P.complex.space) → Path z (f x) →
    ℕ → List (CorePiece (E := E)) → List (SourceEntry (E := E) X z) → Prop
  | terminal (P : CorePiece (E := E)) (h : BoundaryInjective P)
      (f : C(P.complex.space, X)) (x : P.complex.space) (α : Path z (f x)) :
      SourceDecoration P f x α 0 [P]
        [.component ⟨P, f, x, α⟩]
  | nonseparating {P : CorePiece (E := E)}
      {f : C(P.complex.space, X)} {x : P.complex.space} {α : Path z (f x)}
      (w : EssentialCut P) (hconn : IsConnected w.data.cut.space)
      (b : w.data.cut.space) (p : Path x (cutInclusion w.data b))
      (ξ : FundamentalGroup P.complex.space (cutInclusion w.data b))
      (hξ : Subgroup.closure
        (Set.range (FundamentalGroup.map (cutInclusion w.data) b) ∪ {ξ}) = ⊤)
      (replacement : Replacement [basedSource f x α]
        [basedSource (f.comp (cutInclusion w.data)) b (α.trans (p.map f.continuous)),
          {transportedHandleLoop w f b (α.trans (p.map f.continuous)) ξ}])
      {n : ℕ} {leaves : List (CorePiece (E := E))}
      {entries : List (SourceEntry (E := E) X z)}
      (child : SourceDecoration (cutPiece w hconn)
        (f.comp (cutInclusion w.data)) b (α.trans (p.map f.continuous))
        n leaves entries) :
      SourceDecoration P f x α (n + 1) leaves
        (entries ++ [.handle (transportedHandleLoop w f b (α.trans (p.map f.continuous)) ξ)])
  | separating {P : CorePiece (E := E)}
      {f : C(P.complex.space, X)} {x : P.complex.space} {α : Path z (f x)}
      (w : EssentialCut P)
      (c₀ c₁ : ConnectedComponents w.data.cut.space) (hne : c₀ ≠ c₁)
      (h₀ : ∀ b : CoreBall,
        (simplexPrismHomeomorph w.data.prism_homeomorph (0, b) : E) ∈
          (connectedComponentComplex w.data.cut c₀).space)
      (h₁ : ∀ b : CoreBall,
        (simplexPrismHomeomorph w.data.prism_homeomorph (1, b) : E) ∈
          (connectedComponentComplex w.data.cut c₁).space)
      (all_components : ∀ c : ConnectedComponents w.data.cut.space, c = c₀ ∨ c = c₁)
      (b₀ : (componentPiece w c₀).complex.space)
      (b₁ : (componentPiece w c₁).complex.space)
      (p : Path x (componentInclusion w.data c₀ b₀))
      (q : Path (componentInclusion w.data c₀ b₀) (componentInclusion w.data c₁ b₁))
      (replacement : Replacement [basedSource f x α]
        [basedSource (f.comp (componentInclusion w.data c₀)) b₀
            (α.trans (p.map f.continuous)),
          basedSource (f.comp (componentInclusion w.data c₁)) b₁
            ((α.trans (p.map f.continuous)).trans (q.map f.continuous))])
      {n₀ n₁ : ℕ} {leftLeaves rightLeaves : List (CorePiece (E := E))}
      {leftEntries rightEntries : List (SourceEntry (E := E) X z)}
      (left : SourceDecoration (componentPiece w c₀)
        (f.comp (componentInclusion w.data c₀)) b₀
        (α.trans (p.map f.continuous)) n₀ leftLeaves leftEntries)
      (right : SourceDecoration (componentPiece w c₁)
        (f.comp (componentInclusion w.data c₁)) b₁
        ((α.trans (p.map f.continuous)).trans (q.map f.continuous))
        n₁ rightLeaves rightEntries) :
      SourceDecoration P f x α (n₀ + n₁ + 1) (leftLeaves ++ rightLeaves)
        (leftEntries ++ rightEntries)

/-- A complete constructed terminal forest, its exact source provenance,
and a source trace with one step per actual compression. -/
structure TerminalSourceForest (P : CorePiece (E := E)) (f : C(P.complex.space, X))
    (x : P.complex.space) (α : Path z (f x)) where
  steps : ℕ
  leaves : List (CorePiece (E := E))
  entries : List (SourceEntry (E := E) X z)
  tree : CompressionTree P steps leaves
  decoration : SourceDecoration P f x α steps leaves entries
  components_exact : componentPieces entries = leaves
  leaves_nonempty : leaves ≠ []
  terminal : ∀ Q ∈ leaves, BoundaryInjective Q
  inside : ∀ Q ∈ leaves, Q.complex.space ⊆ P.complex.space
  bound : steps + forestComplexity leaves ≤ pieceComplexity P
  trace : Trace steps [basedSource f x α] (entrySources entries)

def FrozenForestSourceGoal : Prop :=
  Module.finrank ℝ E = 3 →
  ∀ (P : CorePiece (E := E)) (X : Type) [TopologicalSpace X] (z : X)
    (f : C(P.complex.space, X)) (x : P.complex.space) (α : Path z (f x)),
    Nonempty (TerminalSourceForest P f x α)

end RauzyN4.ForestSourceGoal

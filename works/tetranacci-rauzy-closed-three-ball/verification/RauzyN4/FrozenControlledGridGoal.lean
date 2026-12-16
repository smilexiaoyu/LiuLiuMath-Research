import RauzyN4.FrozenControlledEdgeGoal
import DifferentialGeometry.Topology.VanKampen.Subdivision

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.ControlledGridGoal
open DifferentialGeometry.Topology.VanKampen
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal ControlledEdgeGoal
set_option autoImplicit false
set_option Elab.async false

abbrev ParameterSquare := unitInterval × unitInterval
abbrev Vertices (n : ℕ) := Fin (n + 1) × Fin (n + 1)
abbrev Edges (n : ℕ) := (Fin n × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin n)

def edgeSource {n : ℕ} : Edges n → Vertices n
  | .inl (i,j) => (i.castSucc,j)
  | .inr (i,j) => (i,j.castSucc)
def edgeTarget {n : ℕ} : Edges n → Vertices n
  | .inl (i,j) => (i.succ,j)
  | .inr (i,j) => (i,j.succ)
def position {n : ℕ} (v : Vertices n) : ParameterSquare :=
  (standardTime n v.1, standardTime n v.2)

def parameterEdge {n : ℕ} (e : Edges n) :
    Path (position (edgeSource e)) (position (edgeTarget e)) := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩
  · exact
      { toFun := fun τ => (Set.Icc.convexComb (standardTime n i.castSucc)
          (standardTime n i.succ) τ, standardTime n j)
        continuous_toFun := by fun_prop
        source' := by simp [position, edgeSource]
        target' := by simp [position, edgeTarget] }
  · exact
      { toFun := fun τ => (standardTime n i, Set.Icc.convexComb
          (standardTime n j.castSucc) (standardTime n j.succ) τ)
        continuous_toFun := by fun_prop
        source' := by simp [position, edgeSource]
        target' := by simp [position, edgeTarget] }

def boundaryVertices (n : ℕ) : Set (Vertices n) :=
  {v | v.1 = 0 ∨ v.1 = Fin.last n ∨ v.2 = 0 ∨ v.2 = Fin.last n}
def boundaryEdges (n : ℕ) : Set (Edges n) :=
  {e | match e with
    | .inl (_,j) => j = 0 ∨ j = Fin.last n
    | .inr (i,_) => i = 0 ∨ i = Fin.last n}
def OnBoundary (z : ParameterSquare) : Prop := z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1

def cell (n : ℕ) (i j : Fin n) : Set ParameterSquare :=
  Icc (standardTime n i.castSucc) (standardTime n i.succ) ×ˢ
    Icc (standardTime n j.castSucc) (standardTime n j.succ)

def ambientSquare (inside : Bool) (O : Set Space3)
    (D : C(ParameterSquare, ↥(closedSide inside ∩ O))) : C(ParameterSquare, Space3) :=
  ⟨fun z => (D z : Space3), continuous_subtype_val.comp D.continuous⟩

/-- An actual finite subdivision is OUTPUT, with ALL shared vertices, all
edges in the same original open side/local domain, and whole-boundary equality. -/
def OriginalControlledGridGoal : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ D : C(ParameterSquare, ↥(closedSide inside ∩ O)),
    (∀ z, OnBoundary z → (D z : Space3) ∈ openSide inside) →
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      (∀ (i j : Fin n) (z : ParameterSquare), z ∈ cell n i j →
        dist (D z : Space3) (D (position (i.castSucc,j.castSucc)) : Space3) < ε) ∧
      Nonempty (EdgeReplacement (openSide inside ∩ O)
        (fun v : Vertices n => (D (position v) : Space3)) edgeSource edgeTarget
        (fun e => (parameterEdge e).map (ambientSquare inside O D).continuous)
        (boundaryVertices n) (boundaryEdges n) ε)

end RauzyN4.ControlledGridGoal

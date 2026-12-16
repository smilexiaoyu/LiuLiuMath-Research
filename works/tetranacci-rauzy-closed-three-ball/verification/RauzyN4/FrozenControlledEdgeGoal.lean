import RauzyN4.DenseSideLocalPaths

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.ControlledEdgeGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
set_option autoImplicit false
set_option Elab.async false

/-- Actual paths in the original open side, with one common value at every
shared vertex. Marked edges retain their ENTIRE original parameterization. -/
structure EdgeReplacement {E V J : Type} [MetricSpace E]
    (U : Set E) (v : V → E) (s t : J → V)
    (P : ∀ e, Path (v (s e)) (v (t e))) (B : Set V) (F : Set J) (ε : ℝ) where
  vertex : V → U
  vertex_close : ∀ x, dist (vertex x : E) (v x) < ε
  vertex_fixed : ∀ x ∈ B, (vertex x : E) = v x
  edge : ∀ e, Path (vertex (s e)) (vertex (t e))
  edge_close : ∀ e τ, dist (edge e τ : E) (P e τ) < ε
  edge_fixed : ∀ e ∈ F, ∀ τ, (edge e τ : E) = P e τ

/-- No replacement vertices, paths, charts, or homotopies are supplied. The
single mesh tolerance precedes all finite edge families. -/
def OriginalControlledEdgeGoal : Prop :=
  ∀ (inside : Bool) (O : Set Space3), IsOpen O →
  ∀ (C : Set Space3), IsCompact C → C ⊆ closedSide inside ∩ O →
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ (V J : Type) [Fintype V] [Fintype J] (v : V → Space3),
      (∀ x, v x ∈ C) →
      ∀ (s t : J → V) (P : ∀ e, Path (v (s e)) (v (t e))),
        (∀ e τ, dist (P e τ) (v (s e)) < η) →
        ∀ (B : Set V) (F : Set J),
          (∀ x ∈ B, v x ∈ openSide inside ∩ O) →
          (∀ e ∈ F, s e ∈ B ∧ t e ∈ B) →
          (∀ e ∈ F, ∀ τ, P e τ ∈ openSide inside ∩ O) →
          Nonempty (EdgeReplacement (openSide inside ∩ O) v s t P B F ε)

end RauzyN4.ControlledEdgeGoal

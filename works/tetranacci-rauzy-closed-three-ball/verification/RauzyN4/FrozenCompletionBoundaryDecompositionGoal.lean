import RauzyN4.FrozenCompletionBoundarySurfaceGoal

noncomputable section
open Set Topology
open scoped Manifold
namespace RauzyN4.CompletionBoundaryDecompositionGoal
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
set_option autoImplicit false
set_option Elab.async false

abbrev ComponentIndex {X : Type} [TopologicalSpace X] (c : Completion X) :=
  ConnectedComponents (ActualBoundary c)

def componentSet {X : Type} [TopologicalSpace X] (c : Completion X)
    (i : ComponentIndex c) : Set (ActualBoundary c) :=
  ConnectedComponents.mk ⁻¹' {i}

def componentImage {X : Type} [TopologicalSpace X] (c : Completion X)
    (i : ComponentIndex c) : Set c.Carrier :=
  Subtype.val '' componentSet c i

def FrozenBoundaryDecompositionGoal : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (c : Completion X),
    BoundaryCharts halfInterior c →
    Finite (ComponentIndex c) ∧
    (⋃ i, componentImage c i) = c.coreᶜ ∧
    Pairwise (fun i j => Disjoint (componentImage c i) (componentImage c j)) ∧
    (∀ i, IsCompact (componentImage c i) ∧ IsConnected (componentImage c i)) ∧
    ∀ i, ∃ charts : ChartedSpace Plane2 ↥(componentSet c i), letI := charts
      IsManifold (𝓡 2) 0 ↥(componentSet c i) ∧
      CompactSpace ↥(componentSet c i) ∧
      SecondCountableTopology ↥(componentSet c i) ∧
      PathConnectedSpace ↥(componentSet c i)

end RauzyN4.CompletionBoundaryDecompositionGoal

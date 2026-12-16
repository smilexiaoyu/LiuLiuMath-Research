import RauzyN4.FiniteBoundarySeparation

/-! Actual boundary components now label all connected sufficiently small
original approaches. The radius and neighborhoods precede the connected set.
This does NOT claim that the neighborhoods are collared or product ends. -/
noncomputable section
open Set Topology
namespace RauzyN4.ActualCompletionBoundaryApproach
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionBoundaryDecompositionGoal CompletionBoundaryApproachGoal
open ActualCompletionBoundarySurface ActualCompletionBoundaryComponents
open FiniteBoundarySeparation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem original_frozen_goal : FrozenBoundaryApproachGoal := by
  intro E _ U p hp c bc N hN hb
  obtain ⟨V,hV,hd,hcover⟩ := actual_boundary_neighborhoods c bc N hN hb
  obtain ⟨delta,hdelta,hcapture⟩ := CompletionEndCapture.single_end_capture
    U p hp c (ComponentIndex c) V (fun i => (hV i).1) hd hcover
  refine ⟨V,hV,hd,hcover,delta,hdelta,?_⟩
  intro A hA hconn
  obtain ⟨i,hi⟩ := hcapture A hA hconn
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  obtain ⟨x,hx⟩ := hconn.nonempty
  exact Set.disjoint_left.mp (hd hji) (hj ⟨x,hx⟩) (hi ⟨x,hx⟩)

/-- A genuine excluded limit point forces a NONEMPTY actual boundary. This
prevents a vacuous empty surface family on original approach problems. -/
theorem boundary_nonempty_of_approach {E : Type} [MetricSpace E]
    (U : Set E) (p : E) (hp : p ∉ U) (hcl : p ∈ closure U)
    (c : Completion ↥U) : (c.coreᶜ).Nonempty := by
  by_contra hn
  have hb : c.coreᶜ ⊆ (∅ : Set c.Carrier) := by
    rw [Set.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨delta,hd,hescape⟩ := CompletionEndCapture.boundary_escape
    U p hp c ∅ isOpen_empty hb
  obtain ⟨x,hball,hx⟩ := mem_closure_iff.mp hcl (Metric.ball p delta)
    Metric.isOpen_ball (Metric.mem_ball_self hd)
  exact hescape ⟨x,hx⟩ hball

theorem componentIndex_nonempty_of_approach {E : Type} [MetricSpace E]
    (U : Set E) (p : E) (hp : p ∉ U) (hcl : p ∈ closure U)
    (c : Completion ↥U) : Nonempty (ComponentIndex c) := by
  obtain ⟨z,hz⟩ := boundary_nonempty_of_approach U p hp hcl c
  exact ⟨ConnectedComponents.mk (⟨z,hz⟩ : ActualBoundary c)⟩

end RauzyN4.ActualCompletionBoundaryApproach

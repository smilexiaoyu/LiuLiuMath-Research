import RauzyN4.BingActualRimDiameterFloor
import RauzyN4.BingMarkedRimVertices
import RauzyN4.BingNamedJoinedWindow

/-! The mesh contains each specified rim point and its actual match.
The joined disks and map that pass the local budget exhibit a point
on the overlap whose full trace fails to land on the new rim. -/

noncomputable section

open Set Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingAntipodalRimWindows

open BingRadialSuccessor (E)
open BingInheritedChart (Chart Candidate)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFaceCandidates (rimRoot firstBudget)
open BingSharedFacePhysical (face)
open BingActualSharedFace (LinkedFace)
open BingActualRimDiameterFloor (pole joined_full_trace_floor)
open BingMarkedRimVertices (produce_marked_moving_faces adjacent_at_vertex)
open BingNamedJoinedWindow (named_joined_window)
open BingMovingFaceMesh (MovingFaces simplex)
open BingMovingFaceEdges (rimEdges)
open BingJoinedAdjacentPatches (Joined SmallPair)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

/-- A common threshold and mesh serve both specified points. The support
and the trace obstruction at each point refer to the same joined map. -/
def MarkedWindows (H : E ≃ₜ E) (W P J L : Set E) (φ : E → E)
    (z : Bool → E) (ε : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ τ > (0 : ℝ), ∃ R Q : BingMovingFaceMesh.Complex,
    MovingFaces H W J L φ τ R Q ∧ ∀ t : Bool,
      let x := z t
      x ∈ (PiecewiseLinear.restrict R J).vertices ∧
      φ x ∈ (PiecewiseLinear.restrict Q L).vertices ∧
      ∃ i j : ↥(rimEdges R J), i ≠ j ∧ x ∈ i.val ∧ x ∈ j.val ∧
        simplex i.val ∩ simplex j.val = {x} ∧
        (φ '' simplex i.val) ∩ (φ '' simplex j.val) = {φ x} ∧
        ∃ (K B₀ B₁ : Set E) (f : E → E),
          Joined H W P (simplex i.val) (simplex j.val) K B₀ B₁ φ f ∧
          f x = φ x ∧ x ∈ K ∧
          (dist (φ x) x + τ/2 < δ → SmallPair H ε B₀ B₁) ∧
          (ε ≤ 2 → SmallPair H ε B₀ B₁ →
            ∃ y ∈ J ∩ (B₀ ∩ B₁), f y ∉ L)

/-- The antipodal parameters on the initial cut force a point of the
complete overlap trace to miss the target even when the same joined
move carries the specified edge pair at the required cost. -/
theorem marked_windows {T : ℕ → Set E} {H₀ : Chart (T 0)} {C : Bool → Set E}
    {c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ}
    {m₀ : BoundaryMatching C (T 0) (T c₀.next.index)} {l outer : ℕ}
    {m₁ : BoundaryMatching C (T c₀.next.index) (T l)}
    {c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ}
    (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer)
    (pos : H₀.map pole ∈ face C) (neg : H₀.map (-pole) ∈ face C)
    {z : Bool → E} (hz : ∀ t, z t ∈ T c₀.next.index ∩ face C) {ε : ℝ} (he : 0 < ε) :
    MarkedWindows c₀.next.chart.map (face C) (T outer ∩ face C)
      (T c₀.next.index ∩ face C) (T l ∩ face C) (m₁.boundary false) z ε := by
  classical
  obtain ⟨δ, hd, win⟩ := named_joined_window link.physical c₀.next.chart.map he
  refine ⟨δ, hd, ?_⟩
  intro τ ht
  let M := Finset.univ.image z
  have hM : (M : Set E) ⊆ T c₀.next.index ∩ face C := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image z from hx)
    exact hz t
  obtain ⟨R, Q, rows, marked⟩ := produce_marked_moving_faces c₀.next.chart link.physical ht M hM
  refine ⟨R, Q, rows, ?_⟩
  intro t
  have inM : z t ∈ M := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
  obtain ⟨old, new⟩ := marked (z t) inM
  obtain ⟨i, j, diff, xi, xj, meet⟩ := adjacent_at_vertex rows link.physical.source_circle old
  obtain ⟨K, B₀, B₁, f, joined, atX, xK, small⟩ := win rows i j xi xj
  refine ⟨old, new, i, j, diff, xi, xj, meet, ?_, K, B₀, B₁, f, joined, atX, xK, small, ?_⟩
  · rw [← rows.common_face i.val i.property.1.1 j.val j.property.1.1, meet, image_singleton]
  · intro he₂ paid
    by_contra! all
    exact (joined_full_trace_floor link pos neg joined ⟨z t, hz t, xK⟩ all).2.2.2 ε he₂ paid

end RauzyN4.BingAntipodalRimWindows

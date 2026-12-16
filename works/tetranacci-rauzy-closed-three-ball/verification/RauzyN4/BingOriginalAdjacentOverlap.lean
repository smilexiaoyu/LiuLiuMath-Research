import RauzyN4.BingJoinedAdjacentPatches
import RauzyN4.BingActualFacePatchProgress

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalAdjacentOverlap

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart (Chart Candidate terminal)
open BingSharedFaceCandidates (rimRoot firstBudget)
open BingSharedFacePhysical (face ProperCap)
open BingActualSharedFace (LinkedFace)
open BingMovingFaceMesh (MovingFaces)
open BingJoinedAdjacentPatches (AdjacentAtMesh)
open R148ActualEuclideanBoundarySphere BingActualFixedWordThreeColor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- On the original fixed-word history choose the first chart and terminal
after the prepaid budget and cutoff. Preserve the actual complete 3D cap
data for both original cells and perform the new pair test on their face,
using the very chart produced by the first update. -/
theorem original_prepaid_adjacent_overlap (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (a : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame a)
      (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1))),
      a ∈ euclideanInside ∧ (∀ q, W (1,q) = boundaryEmbedding q) ∧
      let T := terminal s
      let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
      ∀ ε > (0 : ℝ), ∀ cutoff : ℕ,
      ∃ (N l : ℕ) (C : Bool → Set E)
        (c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ)
        (m₀ : BoundaryMatching C (T 0) (T c₀.next.index))
        (m₁ : BoundaryMatching C (T c₀.next.index) (T l))
        (c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ),
        cutoff < c₀.next.index ∧ c₀.next.index < l ∧ l ≤ N ∧
        (∀ p ∈ fixedWordBoundary, (∃ x ∈ A, dist (c₀.next.chart.map x) p < ε/8) ∧
          ∃ y ∈ A, dist (c₁.next.chart.map y) p < ε/8) ∧
        LinkedFace H₀ C c₀ m₀ m₁ c₁ (N+1) ∧
        (∀ i, ProperCap (T c₀.next.index) (C i) (face C) ∧ ProperCap (T l) (C i) (face C)) ∧
        ∃ δ > (0 : ℝ), ∀ τ > (0 : ℝ), ∃ R Q : BingMovingFaceMesh.Complex,
          R ≠ Q ∧ MovingFaces c₀.next.chart.map (face C) (T c₀.next.index ∩ face C)
            (T l ∩ face C) (m₁.boundary false) τ R Q ∧
          AdjacentAtMesh c₀.next.chart.map (face C) (T (N+1) ∩ face C) (T c₀.next.index ∩ face C)
            (T l ∩ face C) (m₁.boundary false) ε δ τ R := by
  obtain ⟨a,W,F,s,ha,hend,_,pick⟩ := BingActualFacePatchProgress.original_prepaid_face_patches b hb hs
  refine ⟨a,W,F,s,ha,hend,?_⟩
  intro T H₀ ε he cutoff
  obtain ⟨_,N,l,C,c₀,m₀,m₁,c₁,late,kl,lN,_,hits,link,_,⟨_,_,mesh⟩,_⟩ := pick ε he cutoff
  obtain ⟨δ,hd,pairs⟩ := BingJoinedAdjacentPatches.actual_joined_pair link.physical c₀.next.chart.map he
  refine ⟨N,l,C,c₀,m₀,m₁,c₁,late,kl,lN,hits,link,
    fun i => ⟨link.physical.source_cap i,link.physical.target_cap i⟩,δ,hd,?_⟩
  intro τ ht
  obtain ⟨R,Q,ne,data,_⟩ := mesh τ ht
  exact ⟨R,Q,ne,data.rows,pairs data.rows⟩

end RauzyN4.BingOriginalAdjacentOverlap

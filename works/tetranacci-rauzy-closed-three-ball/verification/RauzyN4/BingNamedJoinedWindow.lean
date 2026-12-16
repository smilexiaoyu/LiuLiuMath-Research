import Batteries.Tactic.OpenPrivate
import RauzyN4.BingJoinedAdjacentPatches

noncomputable section

open Set Metric
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingNamedJoinedWindow

open BingRadialSuccessor (E)
open BingMovingFaceMesh (MovingFaces simplex)
open BingMovingFaceEdges (rimEdges)
open BingSharedFacePhysical (PhysicalWitness face)
open BingClosedCellSuccessor (BoundaryMatching)
open BingCompactRimPatch (actual_model)
open BingPairedSupportWindows (PairWindow pair_window small_pair_window_radius)
open BingJoinedAdjacentPatches (Joined SmallPair realize_jointly)
open private rim_stays_inside from RauzyN4.BingJoinedAdjacentPatches

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- Choose the window threshold on the actual face before taking a mesh.
For any specified common endpoint, the joined realization carries the
endpoint to its prescribed match, and the endpoint belongs to its core. -/
theorem named_joined_window {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (p : PhysicalWitness C m₀ m₁ Outer) (H : E ≃ₜ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {τ : ℝ} {R Q : BingMovingFaceMesh.Complex},
      MovingFaces H (face C) (S ∩ face C) (T ∩ face C) (m₁.boundary false) τ R Q →
      ∀ (i j : ↥(rimEdges R (S ∩ face C))) {x : E}, x ∈ i.val → x ∈ j.val →
      ∃ (A B₀ B₁ : Set E) (f : E → E),
        Joined H (face C) (Outer ∩ face C) (simplex i.val) (simplex j.val) A B₀ B₁
          (m₁.boundary false) f ∧ f x = m₁.boundary false x ∧ x ∈ A ∧
        (dist (m₁.boundary false x) x + τ/2 < δ → SmallPair H ε B₀ B₁) := by
  classical
  obtain ⟨m⟩ := actual_model p
  obtain ⟨δ, hδ, pay⟩ := small_pair_window_radius m p.face_disk.isPolyhedron.isCompact H hε
  refine ⟨δ, hδ, ?_⟩
  intro τ R Q rows i j x xi xj
  let φ := m₁.boundary false
  let X := simplex i.val ∪ simplex j.val
  let K := X ∪ φ '' X
  have xi' := subset_convexHull ℝ (i.val : Set E) xi
  have xj' := subset_convexHull ℝ (j.val : Set E) xj
  have xK : x ∈ K := Or.inl (Or.inl xi')
  have oldX : X ⊆ S ∩ face C := union_subset i.property.1.2 j.property.1.2
  have inW : K ⊆ face C \ (Outer ∩ face C) := rim_stays_inside p oldX
  have xc : IsCompact X :=
    (isPolyhedron_convexHull_of_affineIndependent _ (R.indep i.property.1.1)).isCompact.union
      (isPolyhedron_convexHull_of_affineIndependent _ (R.indep j.property.1.1)).isCompact
  have kc : IsCompact K := xc.union (xc.image_of_continuousOn
    (p.face_pl.isPiecewiseAffineOn.continuousOn.mono (oldX.trans inter_subset_right)))
  have chosen : ∃ A B₀ B₁, PairWindow (face C) (Outer ∩ face C) K A B₀ B₁ ∧
      (dist (φ x) x + τ/2 < δ → SmallPair H ε B₀ B₁) := by
    by_cases test : dist (φ x) x + τ/2 < δ
    · obtain ⟨A, B₀, B₁, win, small⟩ := pay K kc ⟨x, xK⟩ inW
        ((BingAdjacentTraceBudget.two_row_diameter rows i.property.1.1 j.property.1.1 xi' xj').trans test)
      exact ⟨A, B₀, B₁, win, fun _ => small⟩
    · obtain ⟨A, B₀, B₁, win⟩ := pair_window m kc ⟨x, xK⟩ inW
      exact ⟨A, B₀, B₁, win, fun h => (test h).elim⟩
  obtain ⟨A, B₀, B₁, win, small⟩ := chosen
  have fixP : EqOn φ id (Outer ∩ face C) := fun z hz =>
    m₁.exterior_fixed false ⟨hz.2.1, p.outer_frontier.symm.subset hz.1⟩
  obtain ⟨f, supported⟩ := realize_jointly m H win kc p.face_pl fixP
  obtain ⟨_, _, contained⟩ := win.core.interior_chart
  exact ⟨A, B₀, B₁, f, supported, supported.left.agrees xi', (contained xK).1, small⟩

end RauzyN4.BingNamedJoinedWindow

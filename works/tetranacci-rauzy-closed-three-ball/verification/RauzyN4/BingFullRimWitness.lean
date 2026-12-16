import Batteries.Tactic.OpenPrivate
import RauzyN4.BingJoinedAdjacentPatches

noncomputable section

open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFullRimWitness

open BingRadialSuccessor (E)
open BingSharedFacePhysical (PhysicalWitness face)
open BingClosedCellSuccessor (BoundaryMatching)
open BingCompactRimPatch (actual_model)
open BingActualRimLocalMaps (EdgeRealization)
open BingPairedSupportWindows (PairWindow pair_window)
open BingJoinedAdjacentPatches (Joined realize_jointly)
open private rim_stays_inside from RauzyN4.BingJoinedAdjacentPatches
open private narrow from RauzyN4.BingCommonSupportRealization

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem edge_subset {W P X Y B : Set E} {φ f : E → E}
    (e : EdgeRealization W P Y B φ f) (h : X ⊆ Y) : EdgeRealization W P X B φ f :=
  { e with
    patch := narrow e.patch (union_subset_union h (image_mono h))
    agrees := e.agrees.mono h }

/-- A single joined move realizes the full old rim. The same map, core,
and supporting disks give joined moves for every pair of its subarcs. -/
theorem full_rim_witness {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (p : PhysicalWitness C m₀ m₁ Outer) (H : E ≃ₜ E) :
    ∃ (K B₀ B₁ : Set E) (f : E → E), EqOn f (m₁.boundary false) (S ∩ face C) ∧
      S ∩ face C ⊆ K ∧ ∀ X Y : Set E, X ⊆ S ∩ face C → Y ⊆ S ∩ face C →
        Joined H (face C) (Outer ∩ face C) X Y K B₀ B₁ (m₁.boundary false) f := by
  let J := S ∩ face C
  let φ := m₁.boundary false
  have wc : IsCompact J := p.source_circle.isPolyhedron.isCompact
  have whole : IsCompact (J ∪ φ '' J) :=
    wc.union (wc.image_of_continuousOn
      (p.face_pl.isPiecewiseAffineOn.continuousOn.mono inter_subset_right))
  have ne : (J ∪ φ '' J).Nonempty := p.source_circle.nonempty.mono subset_union_left
  have off : J ∪ φ '' J ⊆ face C \ (Outer ∩ face C) :=
    rim_stays_inside p (Subset.rfl : J ⊆ S ∩ face C)
  obtain ⟨m⟩ := actual_model p
  obtain ⟨K, B₀, B₁, win⟩ := pair_window m whole ne off
  have win' : PairWindow (face C) (Outer ∩ face C) ((J ∪ J) ∪ φ '' (J ∪ J)) K B₀ B₁ := by
    simpa only [union_self] using win
  have whole' : IsCompact ((J ∪ J) ∪ φ '' (J ∪ J)) := by
    simpa only [union_self] using whole
  have fixP : EqOn φ id (Outer ∩ face C) := fun _ hz =>
    m₁.exterior_fixed false ⟨hz.2.1, p.outer_frontier.symm.subset hz.1⟩
  obtain ⟨f, full⟩ := realize_jointly m H win' whole' p.face_pl fixP
  obtain ⟨_, _, contained⟩ := win.core.interior_chart
  refine ⟨K, B₀, B₁, f, full.left.agrees, fun _ hx => (contained (Or.inl hx)).1, ?_⟩
  intro X Y hX hY
  have sub : X ∪ Y ⊆ J ∪ J := union_subset_union hX hY
  have pair := union_subset_union sub (image_mono (f := φ) sub)
  have left := edge_subset full.left hX
  have right := edge_subset full.right hY
  exact {
    windows := { full.windows with core := narrow full.windows.core pair }
    joint := edge_subset full.joint sub
    left := left
    right := right
    overlap_pl := full.overlap_pl
    onto := full.onto
    both_maps := full.both_maps
    source_image := ⟨left.agrees.image_eq, right.agrees.image_eq⟩
    cost := full.cost }

end RauzyN4.BingFullRimWitness

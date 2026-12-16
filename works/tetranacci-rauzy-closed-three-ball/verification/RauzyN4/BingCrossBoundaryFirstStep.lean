import RauzyN4.BingCrossShellFlags
import RauzyN4.BingSmallSourceCollar
import RauzyN4.BingOriginalMovingSections

noncomputable section
open Set Metric Filter Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCrossBoundaryFirstStep

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (Chart terminal)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

/-- A single first transition of ambient charts. The inverse estimate on the
outer shell is pointwise on the entire original tile outside the new filled
terminal; the inverse of every original boundary point is brought inside. -/
structure First (D₀ D W : Set E) (H g : E ≃ₜ E) (first tail : ℝ) : Prop where
  pl : IsPLHomeomorphOn g univ univ
  fixed : EqOn g id (interior W)ᶜ
  window : g '' W = W
  solid : g '' D₀ = D
  forward : ∀ z, dist ((H.trans g) z) (H z) < first
  inverse : ∀ z, dist ((H.trans g).symm z) (H.symm z) < first
  shell : ∀ z ∈ euclideanTile \ interior D, |‖(H.trans g).symm z‖ - 1| < tail
  across : ∀ p ∈ fixedWordBoundary, g.symm p ∈ euclideanInside

theorem boundary_in_tile : fixedWordBoundary ⊆ euclideanTile := by
  rw [fixedWordBoundary_eq_embedding_range,boundaryEmbedding_range_eq_frontier]
  exact euclideanTile_isCompact.isClosed.frontier_subset

theorem boundary_outside_inside : fixedWordBoundary ⊆ euclideanInsideᶜ := by
  rw [fixedWordBoundary_eq_embedding_range,boundaryEmbedding_range,←euclideanOutside_union_boundary]
  exact subset_union_right

theorem inside_in_tile : euclideanInside ⊆ euclideanTile := by
  rw [euclideanInside_eq_interior]
  exact interior_subset

theorem window_cost (H g : E ≃ₜ E) {W : Set E} (compact : IsCompact W) {first : ℝ}
    (forwardCost : diam W < first) (inverseCost : diam (H.symm '' W) < first)
    (fixed : EqOn g id (interior W)ᶜ) (keep : g '' W = W) :
    (∀ z, dist ((H.trans g) z) (H z) < first) ∧
    (∀ z, dist ((H.trans g).symm z) (H.symm z) < first) := by
  have pos : 0 < first := (diam_nonneg (s := W)).trans_lt forwardCost
  have out : EqOn g id Wᶜ := fixed.mono (compl_subset_compl.mpr interior_subset)
  have pre : g.symm '' W = W := by
    calc
      g.symm '' W = g.symm '' (g '' W) := congrArg (Set.image g.symm) keep.symm
      _ = W := by rw [g.image_symm,g.preimage_image]
  constructor
  · intro z
    change dist (g (H z)) (H z) < first
    by_cases hz : H z ∈ W
    · exact (dist_le_diam_of_mem compact.isBounded (keep.subset (mem_image_of_mem g hz)) hz).trans_lt forwardCost
    · simpa only [out hz,id_eq,dist_self] using pos
  · intro z
    change dist (H.symm (g.symm z)) (H.symm z) < first
    by_cases hz : z ∈ W
    · exact (dist_le_diam_of_mem (compact.image H.symm.continuous).isBounded
        (mem_image_of_mem H.symm (pre.subset (mem_image_of_mem g.symm hz))) (mem_image_of_mem H.symm hz)).trans_lt inverseCost
    · have fz : g z = z := out hz
      have iz : g.symm z = z := g.symm_apply_eq.mpr fz.symm
      simpa only [iz,dist_self] using pos

/-- For a prescribed old point and target point, carry both actual filled
balls and the thin source collar in one ambient PL map. Both whole-space
first-step estimates use the preselected outer window. -/
theorem marked_crossing {D₀ D W : Set E} (d₀ : IsPLBall 3 D₀) (d : IsPLBall 3 D)
    (oldInside : D₀ ⊆ euclideanInside) (inside : D ⊆ euclideanInside)
    (work : IsPLBall 3 W) (enclose : euclideanTile ⊆ interior W)
    (H : E ≃ₜ E) (root : H '' A = frontier D₀) {first tail : ℝ}
    (cost : diam W < first) (invCost : diam (H.symm '' W) < first) (htail : 0 < tail)
    {v x : E} (hv : v ∈ A) (hx : x ∈ frontier D) :
    ∃ g : E ≃ₜ E, First D₀ D W H g first tail ∧ (H.trans g) v = x := by
  let O := interior W ∩ euclideanInside
  have op : IsOpen O := isOpen_interior.inter euclideanInside_isOpen
  have oldWork : D₀ ⊆ interior O := by
    rw [op.interior_eq]
    exact subset_inter (oldInside.trans (inside_in_tile.trans enclose)) oldInside
  obtain ⟨P,hP,oldP,hPO,thin⟩ := BingSmallSourceCollar.small_source_collar d₀ oldWork H root htail
  have pin : P ⊆ O := hPO.trans interior_subset
  have tileNE : euclideanTile.Nonempty := euclideanInside_isConnected.nonempty.mono inside_in_tile
  obtain ⟨Q,hQ,tileQ,qW⟩ :=
    BingSmallSourceCollar.inner_work_ball work euclideanTile_isCompact tileNE enclose
  obtain ⟨g,pl,guard,gD,gP,gW,mark⟩ := BingCrossShellFlags.marked_relative_flags_in_ball
    work d₀ hP oldP (pin.trans inter_subset_left) d hQ (inside.trans (inside_in_tile.trans tileQ)) qW
    (root.subset (mem_image_of_mem H hv)) hx
  obtain ⟨fwd,back⟩ := window_cost H g work.isPolyhedron.isCompact cost invCost guard gW
  have preTile {z : E} (hz : z ∈ euclideanTile) : g.symm z ∈ P := by
    obtain ⟨w,hw,eq⟩ := gP.symm.subset (interior_subset (tileQ hz))
    simpa only [← eq,g.symm_apply_apply] using hw
  have onShell {z : E} (hz : z ∈ euclideanTile \ interior D) :
      g.symm z ∈ P \ interior D₀ := by
    refine ⟨preTile hz.1,?_⟩
    intro bad
    have into := mem_image_of_mem g bad
    rw [g.image_interior,gD,g.apply_symm_apply] at into
    exact hz.2 into
  exact ⟨g,⟨pl,guard,gW,gD,fwd,back,fun _ hz => thin _ (onShell hz),
    fun p hp => (pin (preTile (boundary_in_tile hp))).2⟩,mark⟩

/-- The same first update pays the radial bound on the whole original
frontier, and moves the original preimage of every one of its points. -/
theorem First.on_boundary {D₀ D W : Set E} {H g : E ≃ₜ E} {first tail : ℝ}
    (h : First D₀ D W H g first tail) (din : D ⊆ euclideanInside) :
    ∀ p ∈ fixedWordBoundary, |‖(H.trans g).symm p‖ - 1| < tail ∧
      (H.trans g).symm p ≠ H.symm p := by
  intro p hp
  refine ⟨h.shell p ⟨boundary_in_tile hp,fun hD => boundary_outside_inside hp (din (interior_subset hD))⟩,?_⟩
  intro eq
  have iz : g.symm p = p := H.symm.injective eq
  exact boundary_outside_inside hp (iz ▸ h.across p hp)

theorem First.chart {D₀ D W : Set E} {H g : E ≃ₜ E} {first tail : ℝ}
    (h : First D₀ D W H g first tail) (image : H '' A = frontier D₀) :
    (H.trans g) '' A = frontier D := by
  change (g ∘ H) '' A = frontier D
  rw [image_comp,image,g.image_frontier,h.solid]

end RauzyN4.BingCrossBoundaryFirstStep

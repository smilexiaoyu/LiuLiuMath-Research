import RauzyN4.BingSphereSideFrontier
import DifferentialGeometry.Topology.PiecewiseLinear.SeparatingSurface
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
Independent G1 research, 2026-11-17. NOT NATIVE VERIFIED.
Not part of the current 24-module checkpoint scope.

From an arbitrary original embedded two-sphere, an actual complementary
point and an arbitrary open neighborhood of the sphere, construct a finite
connected two-sided orientable PL closed surface in that exact component
and that neighborhood.  The surface separates the whole original sphere
from the chosen component point.

The initial surface is produced by the actual finite polyhedral-neighborhood
construction in SeparatingSurface.  Its side is proved using the original
component frontier equality and connected closure.  No input PL surface,
ambient embedding extension, side collar, duality certificate or desired
matching/contact data is supplied.  The produced surface can have positive
genus: compression and parameter-matched bands remain separate obligations.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingSidePLSeparatingSurface

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- A true first PL surface in the chosen original side.  Only the
original wild embedding, the actual component point and the requested
open neighborhood are inputs. -/
theorem exists_side_separating_PL_surface_in_neighborhood
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    {a : Space3} (ha : a ∈ (range e)ᶜ)
    {W : Set Space3} (hWo : IsOpen W) (hSW : range e ⊆ W) :
    ∃ (L : Geometry.SimplicialComplex ℝ Space3) (hLfin : L.faces.Finite),
      letI := hLfin.to_subtype
      IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧
      IsOrientable 2 L ∧ IsTwoSided L.space ∧
      L.space ⊆ connectedComponentIn (range e)ᶜ a ∩ W ∧
      Separates L.space (range e) ({a} : Set Space3) := by
  letI : ConnectedSpace SourceSphere :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by
        rw [← Module.finrank_eq_rank]
        norm_num [Space3]) (0 : Space3) (by norm_num : (0 : ℝ) ≤ 1))
  have hScompact : IsCompact (range e) := isCompact_range e.continuous
  have hSconn : IsConnected (range e) := isConnected_range e.continuous
  have hSa : Disjoint (range e) ({a} : Set Space3) := by
    apply disjoint_left.mpr
    intro x hxS hxa
    have hxa' : x = a := mem_singleton_iff.mp hxa
    exact ha (hxa' ▸ hxS)
  obtain ⟨L, hLfin, hL, hLc, hLo, hLt, hLW, hsep⟩ :=
    exists_connected_separating_surface (by simp [Space3])
      hScompact hSconn isClosed_singleton isConnected_singleton hSa hWo hSW
  letI := hLfin.to_subtype
  let U := connectedComponentIn (range e)ᶜ a
  have hComplOpen : IsOpen (range e)ᶜ := hScompact.isClosed.isOpen_compl
  have hfrontier : frontier U = range e :=
    BingSphereSideFrontier.euclidean_frontier_component_eq_range e he ha
  have hScl : range e ⊆ closure U := by
    intro x hx
    have hxfr : x ∈ frontier U := hfrontier.symm.subset hx
    exact hxfr.1
  have hcl : IsPreconnected (closure U) :=
    (show IsPreconnected U from isPreconnected_connectedComponentIn).closure
  have hLS : Disjoint L.space (range e) := by
    apply disjoint_left.mpr
    exact fun x hxL hxS => hsep.left_subset_compl hxS hxL
  have hLfr : Disjoint L.space (frontier (closure U)) :=
    hLS.mono_right (frontier_closure_subset.trans hfrontier.subset)
  have hSmeet : (range e ∩ closure U).Nonempty := by
    obtain ⟨s, hs⟩ := hSconn.nonempty
    exact ⟨s, hs, hScl hs⟩
  have hameet : (({a} : Set Space3) ∩ closure U).Nonempty :=
    ⟨a, mem_singleton a, subset_closure (mem_connectedComponentIn ha)⟩
  have hLcl : L.space ⊆ interior (closure U) :=
    hsep.subset_interior_of_disjoint_frontier hLc.isPreconnected hcl hSmeet hameet hLfr
  have hLU : L.space ⊆ U := by
    intro x hxL
    apply BingSphereSideFrontier.closure_component_inter_open_subset hComplOpen a
    exact ⟨interior_subset (hLcl hxL), disjoint_left.mp hLS hxL⟩
  exact ⟨L, hLfin, hL, hLc, hLo, hLt, fun x hx => ⟨hLU hx, hLW hx⟩, hsep⟩

end RauzyN4.BingSidePLSeparatingSurface

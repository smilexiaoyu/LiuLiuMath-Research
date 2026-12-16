import RauzyN4.BingSurfaceCompressionKernel
import RauzyN4.BingSphereSidePush
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-!
Research continuation, 2026-11-17. NOT NATIVE VERIFIED.

A compact connected set K in the chosen actual side can replace the single
separated point in the PL-sphere construction. Taking K to be the image of
the actual whole-sphere side push forces the resulting PL sphere close to
every original sphere point: each short segment from e(q) to F(q) crosses
the separating PL sphere. The reverse proximity comes from the prescribed
thickening containing the entire PL sphere.

This is two-sided approximation of image sets. No homeomorphism from the
original sphere with pointwise parameter control, small supported ambient
move, common-ball matching, or final ambient straightening is asserted.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingSidePLSphereApproximation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- Produce the first genuine side PL surface separating the full original
sphere from an arbitrary actual compact connected set in that side. -/
theorem exists_side_separating_PL_surface_from_compact_set
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    {a : Space3} (ha : a ∈ (range e)ᶜ)
    {K : Set Space3} (hK : IsCompact K) (hKc : IsConnected K)
    (hKU : K ⊆ connectedComponentIn (range e)ᶜ a)
    {W : Set Space3} (hWo : IsOpen W) (hSW : range e ⊆ W) :
    ∃ (L : Geometry.SimplicialComplex ℝ Space3) (hLfin : L.faces.Finite),
      letI := hLfin.to_subtype
      IsCombinatorialManifold 2 L ∧ IsConnected L.space ∧
      IsOrientable 2 L ∧ IsTwoSided L.space ∧
      L.space ⊆ connectedComponentIn (range e)ᶜ a ∩ W ∧
      Separates L.space (range e) K := by
  letI : SimplyConnectedSpace SourceSphere := sphereTwoSimplyConnectedSpace
  have hScompact : IsCompact (range e) := isCompact_range e.continuous
  have hSconn : IsConnected (range e) := isConnected_range e.continuous
  have hSK : Disjoint (range e) K := by
    apply disjoint_left.mpr
    intro x hxS hxK
    exact connectedComponentIn_subset (range e)ᶜ a (hKU hxK) hxS
  obtain ⟨L, hLfin, hL, hLc, hLo, hLt, hLW, hsep⟩ :=
    exists_connected_separating_surface (by simp [Space3])
      hScompact hSconn hK.isClosed hKc hSK hWo hSW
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
  have hKmeet : (K ∩ closure U).Nonempty := by
    obtain ⟨k, hk⟩ := hKc.nonempty
    exact ⟨k, hk, subset_closure (hKU hk)⟩
  have hLcl : L.space ⊆ interior (closure U) :=
    hsep.subset_interior_of_disjoint_frontier hLc.isPreconnected hcl hSmeet hKmeet hLfr
  have hLU : L.space ⊆ U := by
    intro x hxL
    apply BingSphereSideFrontier.closure_component_inter_open_subset hComplOpen a
    exact ⟨interior_subset (hLcl hxL), disjoint_left.mp hLS hxL⟩
  exact ⟨L, hLfin, hL, hLc, hLo, hLt, fun x hx => ⟨hLU hx, hLW hx⟩, hsep⟩

/-- The compact set and original sphere remain on opposite sides throughout
actual finite compression; the resulting side separator is a genuine PL sphere. -/
theorem exists_side_separating_PL_sphere_from_compact_set
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {K : Set Space3} (hK : IsCompact K) (hKc : IsConnected K)
    (hKU : K ⊆ connectedComponentIn (range e)ᶜ a)
    {W : Set Space3} (hWo : IsOpen W) (hSW : range e ⊆ W) :
    ∃ (P : Geometry.SimplicialComplex ℝ Space3) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧
      IsOrientable 2 P ∧ IsTwoSided P.space ∧
      P.space ⊆ connectedComponentIn (range e)ᶜ a ∩ W ∧
      Separates P.space (range e) K ∧ IsPLSphere 2 P.space := by
  classical
  let U := connectedComponentIn (range e)ᶜ a
  let W₀ : Set Space3 := W \ K
  have hW₀o : IsOpen W₀ := hWo.sdiff hK.isClosed
  have hSW₀ : range e ⊆ W₀ := by
    intro x hx
    refine ⟨hSW hx, ?_⟩
    intro hxK
    exact connectedComponentIn_subset (range e)ᶜ a (hKU hxK) hx
  obtain ⟨V, hVW₀, hVo, hSV, hkernel⟩ :=
    BingSideNeighborhoodKernel.exists_neighborhood_side_fundamentalGroup_map_eq_one
      e he a ha hfill hW₀o hSW₀
  obtain ⟨L, hLfin, hL, hLc, _hLo, _hLt, hLUV, hLsep⟩ :=
    exists_side_separating_PL_surface_from_compact_set e he ha hK hKc hKU hVo hSV
  let A : Set Space3 := U ∩ W₀
  have hAo : IsOpen A :=
    ((isCompact_range e.continuous).isClosed.isOpen_compl.connectedComponentIn).inter hW₀o
  have hLA : L.space ⊆ A := fun x hx => ⟨(hLUV hx).1, hVW₀ (hLUV hx).2⟩
  have hAUV : A ⊆ U ∩ W := fun x hx => ⟨hx.1, hx.2.1⟩
  let j : C(L.space, ↥(U ∩ V)) := ⟨Set.inclusion hLUV, continuous_inclusion hLUV⟩
  let i := BingSideNeighborhoodKernel.interInclusion U hVW₀
  have hLzero : ∀ x : L.space, ∀ g : FundamentalGroup L.space x,
      FundamentalGroup.map
        (⟨Set.inclusion hLA, continuous_inclusion hLA⟩ : C(L.space, A)) x g = 1 := by
    intro x g
    have h := hkernel (j x) (FundamentalGroup.map j x g)
    change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map g j) i =
      Path.Homotopic.Quotient.refl (i (j x)) at h
    rw [← Path.Homotopic.Quotient.map_comp] at h
    exact h
  letI : SimplyConnectedSpace SourceSphere := sphereTwoSimplyConnectedSpace
  have hSc : IsPreconnected (range e) := (isConnected_range e.continuous).isPreconnected
  have hSA : range e ⊆ Aᶜ := by
    intro x hx hxA
    exact connectedComponentIn_subset (range e)ᶜ a hxA.1 hx
  have hKA : K ⊆ Aᶜ := fun x hx hxA => hxA.2.2 hx
  obtain ⟨P, hPfin, hP, hPc, hPo, hPt, hPA, hPsep, hPsphere⟩ :=
    BingSurfaceCompressionKernel.exists_separating_PL_sphere_of_zero_inclusion
      (by simp [Space3]) hAo hSc hKc.isPreconnected hSA hKA
      L hLfin hL hLc hLA hLsep hLzero
  exact ⟨P, hPfin, hP, hPc, hPo, hPt, hPA.trans hAUV, hPsep, hPsphere⟩

/-- Actual PL spheres approximate the entire original sphere in both set
directions at every positive scale, while lying in the chosen original side.
The proof uses the real whole-sphere push as the compact separated set, and
actual connected-segment crossing to pay the reverse distance estimate. -/
theorem exists_side_PL_sphere_two_sided_approximation
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ (P : Geometry.SimplicialComplex ℝ Space3) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧
      IsOrientable 2 P ∧ IsTwoSided P.space ∧ IsPLSphere 2 P.space ∧
      P.space ⊆ connectedComponentIn (range e)ᶜ a ∧
      (∀ x ∈ P.space, ∃ q : SourceSphere, dist x (e q) < epsilon) ∧
      (∀ q : SourceSphere, ∃ x ∈ P.space, dist (e q) x < epsilon) := by
  letI : SimplyConnectedSpace SourceSphere := sphereTwoSimplyConnectedSpace
  obtain ⟨F, hFU, hnear⟩ :=
    BingSphereSidePush.exists_sphere_map_into_component e he a ha hfill hepsilon
  have hFc : IsCompact (range F) := isCompact_range F.continuous
  have hFconn : IsConnected (range F) := isConnected_range F.continuous
  obtain ⟨P, hPfin, hP, hPc, hPo, hPt, hPW, hsep, hPsphere⟩ :=
    exists_side_separating_PL_sphere_from_compact_set e he a ha hfill
      hFc hFconn hFU isOpen_thickening (self_subset_thickening hepsilon (range e))
  refine ⟨P, hPfin, hP, hPc, hPo, hPt, hPsphere,
    fun x hx => (hPW hx).1, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := mem_thickening_iff.mp (hPW hx).2
    obtain ⟨q, rfl⟩ := hy
    exact ⟨q, hdist⟩
  · intro q
    obtain ⟨x, hxP, hxseg⟩ := hsep.inter_nonempty_of_isPreconnected
      (convex_segment (𝕜 := ℝ) (e q) (F q)).isPreconnected
      ⟨e q, ⟨q, rfl⟩, left_mem_segment ℝ (e q) (F q)⟩
      ⟨F q, ⟨q, rfl⟩, right_mem_segment ℝ (e q) (F q)⟩
    refine ⟨x, hxP, ?_⟩
    calc
      dist (e q) x = dist x (e q) := dist_comm _ _
      _ ≤ dist (e q) (F q) :=
        mem_closedBall.mp (segment_subset_closedBall_left (e q) (F q) hxseg)
      _ < epsilon := by simpa only [dist_comm] using hnear q

end RauzyN4.BingSidePLSphereApproximation

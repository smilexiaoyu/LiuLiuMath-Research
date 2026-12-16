import RauzyN4.ActualDiskEndpointRepair
import RauzyN4.ActualConeArcFold
import RauzyN4.EndpointFoldLocalization

/-!
The actual endpoint repair with its genuine normal fold along a whole
short ray.  The link crossing, the local ambient move, the signed
cofaces, and the shortening are all produced internally.  The whole
short ray lies in the prescribed open support neighborhood.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.DiskEndpointFoldRepair

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local instance endpointFoldDecidableEq : DecidableEq E3 := Classical.decEq _
open TwoEndpointProtectedTransversality

structure Data (K F : Geometry.SimplicialComplex ℝ E3) (Q : Set E3)
    (x : E3) (U : Set E3) extends ActualDiskEndpointRepair.Data K F Q x U where
  segment_subset : segment ℝ x endpoint ⊆ U
  fold_germ : ∀ z ∈ segment ℝ x endpoint, z ≠ x → z ≠ endpoint →
    HasFoldGerm (motion '' Q) F.space z

/-- The actual cone germ is transported to the actual moved disk on
an internally shortened segment. -/
theorem of_actual_links
    {K F : Geometry.SimplicialComplex ℝ E3} [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hFK : F.space ⊆ K.space) {Q : Set E3} {x : E3} {U : Set E3}
    (D : ActualDiskEndpointLinks.Data K F Q x U) (hU : IsOpen U) (hxU : x ∈ U) :
    Nonempty (Data K F Q x U) := by
  obtain ⟨R, hRc, hRgerm⟩ :=
    ActualDiskEndpointRepair.of_actual_links_with_cone_germ (by simp) hK hFK D
  have hxc : x ≠ D.crossing := by
    rw [← hRc]
    exact R.endpoint_ne.symm
  have hseam : ∀ᶠ z in 𝓝 x, z ∈ F.space ↔ z ∈ coneSet x D.seamArc := by
    filter_upwards [D.seam_germ] with z hz
    exact hz.symm
  have hinter : ∀ᶠ z in 𝓝 x,
      z ∈ (R.motion '' Q) ∩ F.space ↔ z ∈ segment ℝ x D.crossing := by
    rw [← hRc]
    exact R.intersection_germ
  have hmodel : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasFoldGerm (coneSet x D.newArc) (coneSet x D.seamArc)
        (AffineMap.lineMap (k := ℝ) x D.crossing t) := by
    intro t ht
    simpa only [AffineMap.lineMap_apply_module', add_comm] using
      ActualConeArcFold.exists_actual_fold_on_inner_ray D ht
  obtain ⟨c, hxc', hseg, hgerm, hfold⟩ :=
    EndpointFoldLocalization.exists_shortened_endpoint_fold_in_open
      hxc hRgerm hseam hinter hmodel hU hxU
  exact ⟨{
    motion := R.motion
    motion_pl := R.motion_pl
    outside := R.outside
    carrier_pl := R.carrier_pl
    boundary_fixed := R.boundary_fixed
    fixed := R.fixed
    endpoint := c
    endpoint_ne := hxc'.symm
    intersection_germ := hgerm
    segment_subset := hseg
    fold_germ := hfold }⟩

/-- Original-data producer.  In particular the caller does not supply
the generic link crossing, either signed coface, or a fold chart. -/
theorem exists_actual_endpoint_fold_repair
    (K F : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    {X Y : Set E3} (hX : IsPolyhedron X) (hY : IsPolyhedron Y)
    (hcover : K.space = X ∪ Y) (hmeet : X ∩ Y = F.space)
    {Q : Set E3} {r : (Fin 3 → ℝ) → E3}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q)
    (hQK : Q ⊆ K.space)
    (hQproper : Q ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2)
    {A B : Set E3} {α β : ℝ → E3}
    (hα : IsPLHomeomorphOn α (Icc (0 : ℝ) 1) A)
    (hβ : IsPLHomeomorphOn β (Icc (0 : ℝ) 1) B)
    (hrim : r '' stdSimplexBoundary 2 = A ∪ B)
    (hAX : A ⊆ X) (hBY : B ⊆ Y)
    {x y : E3} (hxy : x ≠ y)
    (hα0 : α 0 = x) (hα1 : α 1 = y) (hβ0 : β 0 = x) (hβ1 : β 1 = y)
    (hAF : A ∩ F.space = {x, y}) (hBF : B ∩ F.space = {x, y})
    (hxFbd : x ∈ (boundaryComplex 2 F).space)
    (hFproper : ∀ᶠ z in 𝓝 x,
      (z ∈ F.space ∧ z ∈ (boundaryComplex 3 K).space) ↔
        z ∈ (boundaryComplex 2 F).space)
    {U : Set E3} (hU : IsOpen U) (hxU : x ∈ U) :
    Nonempty (Data K F Q x U) := by
  obtain ⟨D⟩ := ActualDiskEndpointLinks.exists_actual_endpoint_links K F hK hF hX hY
    hcover hmeet hr hQK hQproper hα hβ hrim hAX hBY hxy hα0 hα1 hβ0 hβ1
    hAF hBF hxFbd hFproper hU hxU
  have hFK : F.space ⊆ K.space := by
    intro z hz
    exact hcover.symm.subset (Or.inl (hmeet.symm.subset hz).1)
  exact of_actual_links hK hFK D hU hxU

end RauzyN4.DiskEndpointFoldRepair

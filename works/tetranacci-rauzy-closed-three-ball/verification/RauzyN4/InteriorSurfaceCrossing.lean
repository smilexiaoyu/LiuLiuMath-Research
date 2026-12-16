import RauzyN4.PinnedLoopCompatible

/-! A crossing of two actual surface interiors has two full sheets.
Half-plane sheet models are excluded by an internally produced planar
disk parameter and the paid invariance-of-domain argument. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.InteriorSurfaceCrossing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _

theorem exists_interior_parameter
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) {x : E} (hx : x ∈ K.space)
    (hnot : x ∉ (boundaryComplex 2 K).space) :
    ∃ (P : Set Plane) (f : Plane → E) (c : Plane),
      IsPLHomeomorphOn f P (f '' P) ∧ c ∈ interior P ∧ f c = x ∧
        ∀ᶠ z in 𝓝 x, z ∈ f '' P ↔ z ∈ K.space := by
  obtain ⟨D, hD, hDK', hDn⟩ := hK.exists_isPLBall_subset_of_mem_nhdsWithin hx
    (show (univ : Set E) ∈ 𝓝[K.space] x from Filter.univ_mem)
  have hDK : D ⊆ K.space := hDK'.trans inter_subset_left
  have hxD : x ∈ D := mem_of_mem_nhdsWithin hx hDn
  obtain ⟨L, hLfin, hLspace⟩ := hD.isPolyhedron.exists_simplicialComplex
  letI : Finite L.faces := hLfin.to_subtype
  have hLball : IsPLBall 2 L.space := hLspace.symm ▸ hD
  have hxL : x ∈ L.space := hLspace.symm.subset hxD
  have hxLB : x ∉ (boundaryComplex 2 L).space := by
    intro hb
    exact hnot ((mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K L hK
      hLball.isCombinatorialManifoldWithBoundary (hLspace.subset.trans hDK) hxL
      (hLspace.symm ▸ hDn)).mp hb)
  obtain ⟨r, hr⟩ := hD
  have hxcore : x ∈ D \ r '' stdSimplexBoundary 2 := by
    rw [hr.image_stdSimplexBoundary_eq_boundaryComplex L hLspace]
    exact ⟨hxD, hxLB⟩
  obtain ⟨z, hz, hzx⟩ : x ∈ r '' openSimplex (stdVertices 1) := by
    rwa [hr.image_openSimplex_stdVertices]
  obtain ⟨T, hT, hcard, -, -, -⟩ :=
    exists_affineIndependent_openSimplex_subset (E := Plane) (n := 1)
      (by simp) 0 Filter.univ_mem
  let P := convexHull ℝ (T : Set Plane)
  have hP : IsPLBall 2 P := isPLBall_convexHull_of_affineIndependent T hT hcard
  obtain ⟨k, hk⟩ := hP
  let f : Plane → E := r ∘ Function.invFunOn k (stdSimplex ℝ (Fin 3))
  have hf : IsPLHomeomorphOn f P D := hk.symm.trans hr
  have hc : k z ∈ interior P := by
    rw [← hk.image_openSimplex_eq_interior]
    exact mem_image_of_mem k hz
  have hfc : f (k z) = x := by
    change r (Function.invFunOn k (stdSimplex ℝ (Fin 3)) (k z)) = x
    rw [hk.bijOn.invOn_invFunOn.1 (openSimplex_stdVertices_subset_stdSimplex hz), hzx]
  refine ⟨P, f, k z, hf.image_eq.symm ▸ hf, hc, hfc, ?_⟩
  obtain ⟨U, hU, hUD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hDn
  filter_upwards [hU] with y hy
  rw [hf.image_eq]
  exact ⟨fun hyD => hDK hyD, fun hyK => hUD ⟨hy, hyK⟩⟩

/-- The stronger two-sided crossing is a conclusion, not a new
regularity assumption on either actual surface. -/
theorem has_two_sided_crossing
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    {x : E} (hxK : x ∈ K.space) (hxL : x ∈ L.space)
    (hxKB : x ∉ (boundaryComplex 2 K).space)
    (hxLB : x ∉ (boundaryComplex 2 L).space)
    (hcross : HasPLCrossingAt K.space L.space x) :
    HasPLTwoSidedCrossingAt K.space L.space x := by
  obtain ⟨U, V, h, R, S, α, β, hU, hV, hxU, hh, hhx,
    hRdim, hSdim, hIdim, hsup, hα, hβ, -, hlocal⟩ := hcross
  have hαzero : α = 0 := by
    rcases hα with hzero | ⟨v, hv, hvα⟩
    · exact hzero
    · obtain ⟨P, f, c, hf, hc, hfc, hgerm⟩ := exists_interior_parameter K hK hxK hxKB
      have hhalf : ∀ᶠ z in 𝓝 x, z ∈ f '' P ↔ h z ∈ R ∧ 0 ≤ α (h z) := by
        filter_upwards [hgerm, hlocal] with z hzg hzl
        exact hzg.trans hzl.1
      have hfront := mem_frontier_of_halfPlane_sheet_model (by simp : Module.finrank ℝ Plane = 2)
        (interior_subset hc) (Subset.refl P) self_mem_nhdsWithin hfc hf hU hxU hh hhx
        hRdim hv.1 hvα hhalf
      exact ((mem_frontier_iff_notMem_interior (interior_subset hc)).mp hfront hc).elim
  have hβzero : β = 0 := by
    rcases hβ with hzero | ⟨v, hv, hvβ⟩
    · exact hzero
    · obtain ⟨P, f, c, hf, hc, hfc, hgerm⟩ := exists_interior_parameter L hL hxL hxLB
      have hhalf : ∀ᶠ z in 𝓝 x, z ∈ f '' P ↔ h z ∈ S ∧ 0 ≤ β (h z) := by
        filter_upwards [hgerm, hlocal] with z hzg hzl
        exact hzg.trans hzl.2
      have hfront := mem_frontier_of_halfPlane_sheet_model (by simp : Module.finrank ℝ Plane = 2)
        (interior_subset hc) (Subset.refl P) self_mem_nhdsWithin hfc hf hU hxU hh hhx
        hSdim hv.2 hvβ hhalf
      exact ((mem_frontier_iff_notMem_interior (interior_subset hc)).mp hfront hc).elim
  refine ⟨U, V, h, R, S, hU, hV, hxU, hh, hhx, hRdim, hSdim, hIdim, hsup, ?_⟩
  filter_upwards [hlocal] with z hz
  simpa only [hαzero, hβzero, LinearMap.zero_apply, le_refl, and_true] using hz

end RauzyN4.InteriorSurfaceCrossing

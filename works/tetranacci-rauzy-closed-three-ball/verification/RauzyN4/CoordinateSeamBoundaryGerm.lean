import RauzyN4.DiskSeamCoordinates

/-!
The actual coordinate trace is proper near the original disk.  The
derived ball may have other boundary away from that disk, so the
conclusion is an ambient germ, obtained from local coincidence of the
original and derived carriers and transported through the actual PL
chart.  No global properness of the whole coordinate trace is assumed.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CoordinateSeamBoundaryGerm

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem boundaryComplex_eq_canonical
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (d : DecidableEq G) (n : ℕ) (K : Geometry.SimplicialComplex ℝ G) :
    @boundaryComplex G _ _ d n K = @boundaryComplex G _ _ (Classical.decEq G) n K :=
  congrArg (fun d' : DecidableEq G => @boundaryComplex G _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq G))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem mem_image_iff_inverse_mem
    {f : E → E3} {S T : Set E} {V : Set E3}
    (hf : IsPLHomeomorphOn f S V) (hTS : T ⊆ S) {z : E3} (hz : z ∈ V) :
    z ∈ f '' T ↔ Function.invFunOn f S z ∈ T := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hi : Function.invFunOn f S z = y :=
      (congrArg (Function.invFunOn f S) he).symm.trans
        (hf.bijOn.invOn_invFunOn.1 (hTS hy))
    exact hi.symm ▸ hy
  · intro h
    exact ⟨Function.invFunOn f S z, h, hf.bijOn.invOn_invFunOn.2 hz⟩

/-- Near each original disk/seam point, coordinate membership in the
three-dimensional boundary is exactly intrinsic seam-boundary
membership.  The final neighbourhood is ambient Euclidean, not merely
relative to the ball. -/
theorem coordinate_seam_proper_germ
    (K F : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F) (hFK : F.space ⊆ K.space)
    (hproper : F.space ∩ (boundaryComplex 3 K).space = (boundaryComplex 2 F).space)
    {Q : Set E} (C : DiskSeamCoordinates.Data K F Q)
    (modelK : Geometry.SimplicialComplex ℝ E3) [Finite modelK.faces]
    (hmodelK : modelK.space = C.model)
    (x : E) (hxQF : x ∈ Q ∩ F.space) :
    ∀ᶠ z in 𝓝 (C.chart x),
      (z ∈ C.modelSeam.space ∧ z ∈ (boundaryComplex 3 modelK).space) ↔
        z ∈ (boundaryComplex 2 C.modelSeam).space := by
  classical
  letI : Finite C.neighborhood.faces := C.neighborhood_finite.to_subtype
  letI : Finite C.trace.faces := C.trace_finite.to_subtype
  letI : Finite C.modelSeam.faces := C.modelSeam_finite.to_subtype
  have hN : IsCombinatorialManifoldWithBoundary 3 C.neighborhood :=
    C.neighborhood_ball.isCombinatorialManifoldWithBoundary
  have hLN : C.trace.space ⊆ C.neighborhood.space :=
    C.trace_eq.symm.subset.trans inter_subset_left
  have hLF : C.trace.space ⊆ F.space := C.trace_eq.symm.subset.trans inter_subset_right
  obtain ⟨U, hU, hxU, hUN⟩ := mem_nhdsWithin.mp (C.neighborhood_germ x hxQF.1)
  have hlocal (y : E) (hyU : y ∈ U) (hyN : y ∈ C.neighborhood.space) :
      (y ∈ C.trace.space ∧ y ∈ (boundaryComplex 3 C.neighborhood).space) ↔
        y ∈ (boundaryComplex 2 C.trace).space := by
    have hNnb : C.neighborhood.space ∈ 𝓝[K.space] y :=
      mem_nhdsWithin.mpr ⟨U, hU, hyU, hUN⟩
    have hNb : y ∈ (boundaryComplex 3 C.neighborhood).space ↔
        y ∈ (boundaryComplex 3 K).space :=
      mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K C.neighborhood
        hK hN C.neighborhood_subset hyN hNnb
    have hLnb : C.trace.space ∈ 𝓝[F.space] y := by
      rw [← C.trace_eq]
      exact Filter.inter_mem ((nhdsWithin_mono y hFK) hNnb) self_mem_nhdsWithin
    have hLb (hyL : y ∈ C.trace.space) :
        y ∈ (boundaryComplex 2 C.trace).space ↔ y ∈ (boundaryComplex 2 F).space :=
      mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin F C.trace
        hF C.trace_manifold hLF hyL hLnb
    constructor
    · rintro ⟨hyL, hyB⟩
      exact (hLb hyL).mpr (hproper.subset ⟨hLF hyL, hNb.mp hyB⟩)
    · intro hyB
      have hyL := boundaryComplex_space_subset 2 C.trace hyB
      exact ⟨hyL, hNb.mpr (hproper.symm.subset ((hLb hyL).mp hyB)).2⟩
  have hφK : IsPLHomeomorphOn C.chart C.neighborhood.space modelK.space := by
    rw [hmodelK]
    exact C.chart_pl
  have hφL : IsPLHomeomorphOn C.chart C.trace.space C.modelSeam.space := by
    rw [C.modelSeam_space]
    exact C.chart_pl.restrict (isPolyhedron_space C.trace) hLN
  have hBdN : (boundaryComplex 3 modelK).space =
      C.chart '' (boundaryComplex 3 C.neighborhood).space := by
    simpa only [boundaryComplex_eq_canonical] using
      boundaryComplex_space_of_isPLHomeomorphOn C.neighborhood modelK hN hφK
  have hBdL : (boundaryComplex 2 C.modelSeam).space =
      C.chart '' (boundaryComplex 2 C.trace).space := by
    simpa only [boundaryComplex_eq_canonical] using
      boundaryComplex_space_of_isPLHomeomorphOn C.trace C.modelSeam C.trace_manifold hφL
  have hxN : x ∈ C.neighborhood.space := C.disk_subset hxQF.1
  have hxM : C.chart x ∈ C.model := C.chart_pl.bijOn.mapsTo hxN
  let inv : E3 → E := Function.invFunOn C.chart C.neighborhood.space
  have hinvx : inv (C.chart x) = x := C.chart_pl.bijOn.invOn_invFunOn.1 hxN
  have hInvU : ∀ᶠ z in 𝓝[C.model] (C.chart x), inv z ∈ U := by
    have hcont : ContinuousWithinAt inv C.model (C.chart x) :=
      C.chart_pl.symm.isPiecewiseAffineOn.continuousOn (C.chart x) hxM
    have hnear : U ∈ 𝓝 (inv (C.chart x)) := by
      rw [hinvx]
      exact hU.mem_nhds hxU
    exact hcont hnear
  have hwithin : ∀ᶠ z in 𝓝[C.model] (C.chart x),
      (z ∈ C.modelSeam.space ∧ z ∈ (boundaryComplex 3 modelK).space) ↔
        z ∈ (boundaryComplex 2 C.modelSeam).space := by
    filter_upwards [hInvU, self_mem_nhdsWithin] with z hzU hzM
    have hyN : inv z ∈ C.neighborhood.space := C.chart_pl.symm.bijOn.mapsTo hzM
    have hSeam : z ∈ C.modelSeam.space ↔ inv z ∈ C.trace.space := by
      rw [C.modelSeam_space]
      exact mem_image_iff_inverse_mem C.chart_pl hLN hzM
    have hBoundary : z ∈ (boundaryComplex 3 modelK).space ↔
        inv z ∈ (boundaryComplex 3 C.neighborhood).space := by
      rw [hBdN]
      exact mem_image_iff_inverse_mem C.chart_pl
        (boundaryComplex_space_subset 3 C.neighborhood) hzM
    have hSeamBoundary : z ∈ (boundaryComplex 2 C.modelSeam).space ↔
        inv z ∈ (boundaryComplex 2 C.trace).space := by
      rw [hBdL]
      exact mem_image_iff_inverse_mem C.chart_pl
        ((boundaryComplex_space_subset 2 C.trace).trans hLN) hzM
    rw [hSeam, hBoundary, hSeamBoundary]
    exact hlocal (inv z) hzU hyN
  have hSeamModel : C.modelSeam.space ⊆ C.model := by
    rw [C.modelSeam_space]
    rintro z ⟨y, hy, rfl⟩
    exact C.chart_pl.bijOn.mapsTo (hLN hy)
  obtain ⟨V, hV, hxV, hVP⟩ := mem_nhdsWithin.mp hwithin
  filter_upwards [hV.mem_nhds hxV] with z hzV
  by_cases hzM : z ∈ C.model
  · exact hVP ⟨hzV, hzM⟩
  · constructor
    · rintro ⟨hzS, -⟩
      exact (hzM (hSeamModel hzS)).elim
    · intro hzB
      exact (hzM (hSeamModel (boundaryComplex_space_subset 2 C.modelSeam hzB))).elim

end RauzyN4.CoordinateSeamBoundaryGerm

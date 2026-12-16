import RauzyN4.SurfaceBoundaryPush

/-!
An actual interior PL circle in a finite orientable surface has an
internally constructed finite closed one-dimensional source, a
centered closed product neighborhood avoiding the surface boundary,
and an actual open two-sided collar of its literal inclusion.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceCircleProductNeighborhood

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1

structure Data (K : Geometry.SimplicialComplex ℝ E) (C : Set E) (hCK : C ⊆ K.space) where
  source : Geometry.SimplicialComplex ℝ E
  finite_source : source.faces.Finite
  source_space : source.space = C
  source_manifold : IsCombinatorialManifold 1 source
  source_interior : source.space ⊆ K.space \ (boundaryComplex 2 K).space
  region : Set E
  region_polyhedron : IsPolyhedron region
  region_interior : region ⊆ K.space \ (boundaryComplex 2 K).space
  region_neighborhood : region ∈ 𝓝ˢ[K.space] C
  map : E × ℝ → E
  product : IsPLHomeomorphOn map (source.space ×ˢ I) region
  middle : ∀ x ∈ source.space, map (x, 1 / 2) = x
  collar : ThreeManifold.TwoSidedCollar (Set.inclusion hCK)
  collar_in_region : Set.range collar.toFun ⊆ ((↑) : K.space → E) ⁻¹' region

/-- The same construction may be made in any actual relative
neighborhood of the given circle.  Both the product and the open
collar are produced here and stay inside that chosen neighborhood. -/
theorem exists_in_neighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {C U : Set E} (hC : IsPLSphere 1 C) (hCK : C ⊆ K.space)
    (hBd : Disjoint C (boundaryComplex 2 K).space) (hU : U ∈ 𝓝ˢ[K.space] C) :
    ∃ D : Data K C hCK, D.region ⊆ U := by
  obtain ⟨A, hAfin, hAspace⟩ := hC.isPolyhedron.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  have hAC : IsPLSphere 1 A.space := hAspace.symm ▸ hC
  have hA : IsCombinatorialManifold 1 A := hAC.isCombinatorialManifold
  have hAint : A.space ⊆ K.space \ (boundaryComplex 2 K).space := by
    intro x hx
    have hxC := hAspace.subset hx
    exact ⟨hCK hxC, fun hb => Set.disjoint_left.mp hBd hxC hb⟩
  obtain ⟨W, ρ, hW, hWint, hWU, hWnhds, hρ, hzero⟩ :=
    hK.exists_bicollar_of_isPLSphere_one K hor hC hCK hBd hU
  have hWK : W ⊆ K.space := hWint.trans sdiff_subset
  have ht : IsPLHomeomorphOn (fun t : ℝ => 2 * t - 1) I J := by
    simpa only [sub_eq_add_neg] using isPLHomeomorphOn_mul_add_Icc
      (m := 2) (c := -1) (a := 0) (b := 1) (a' := -1) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
  let F : E × ℝ → E := fun p => ρ (p.1, 2 * p.2 - 1)
  have hF : IsPLHomeomorphOn F (A.space ×ˢ I) W := by
    rw [hAspace]
    exact (hC.isPolyhedron.isPLHomeomorphOn_id.prodMap ht).trans hρ
  have hmiddle (x : E) (hx : x ∈ A.space) : F (x, 1 / 2) = x := by
    change ρ (x, 2 * (1 / 2) - 1) = x
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
    exact hzero x (hAspace.subset hx)
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC.isPolyhedron.isCompact
  let q : C × J ≃ₜ W := (Homeomorph.Set.prod C J).symm.trans hρ.homeomorph
  let k : C × J → K.space := Set.inclusion hWK ∘ q
  have hk : _root_.Topology.IsEmbedding k :=
    (_root_.Topology.IsEmbedding.inclusion hWK).comp q.isEmbedding
  have hkzero : ∀ x : C, k (x, ⟨0, by norm_num⟩) = Set.inclusion hCK x := by
    intro x
    exact Subtype.ext (hzero x x.property)
  have hkrange : Set.range k = ((↑) : K.space → E) ⁻¹' W := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (q z).property
    · intro hy
      obtain ⟨z, hz⟩ := q.surjective ⟨y.val, hy⟩
      refine ⟨z, ?_⟩
      apply Subtype.ext
      change (q z).val = y.val
      exact congrArg Subtype.val hz
  have herange : Set.range (Set.inclusion hCK) = ((↑) : K.space → E) ⁻¹' C := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property
    · intro hy
      exact ⟨⟨y.val, hy⟩, rfl⟩
  have hknhds : Set.range k ∈ 𝓝ˢ (Set.range (Set.inclusion hCK)) := by
    rw [hkrange, herange]
    apply mem_nhdsSet_subtype_iff_nhdsSetWithin.mpr
    simpa only [Subtype.image_preimage_coe, inter_eq_right.mpr hWK,
      inter_eq_right.mpr hCK] using hWnhds
  obtain ⟨c, hc⟩ := exists_twoSidedCollar_of_closedInterval zero_lt_one k hk hkzero hknhds
  have hcW : Set.range c.toFun ⊆ ((↑) : K.space → E) ⁻¹' W := by
    rwa [hkrange] at hc
  exact ⟨{
    source := A
    finite_source := hAfin
    source_space := hAspace
    source_manifold := hA
    source_interior := hAint
    region := W
    region_polyhedron := hW
    region_interior := hWint
    region_neighborhood := hWnhds
    map := F
    product := hF
    middle := hmiddle
    collar := c
    collar_in_region := hcW }, hWU⟩

/-- No product or collar is supplied by the caller. -/
theorem exists_product_neighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {C : Set E} (hC : IsPLSphere 1 C) (hCK : C ⊆ K.space)
    (hBd : Disjoint C (boundaryComplex 2 K).space) : Nonempty (Data K C hCK) := by
  obtain ⟨D, _⟩ := exists_in_neighborhood K hK hor hC hCK hBd (U := univ) Filter.univ_mem
  exact ⟨D⟩

/-- The single actual-interior inclusion is also a sufficient input. -/
theorem exists_of_interior_circle
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {C : Set E} (hC : IsPLSphere 1 C)
    (hCint : C ⊆ K.space \ (boundaryComplex 2 K).space) :
    Nonempty (Data K C (hCint.trans sdiff_subset)) := by
  apply exists_product_neighborhood K hK hor hC (hCint.trans sdiff_subset)
  exact Set.disjoint_left.mpr (fun x hx hxb => (hCint hx).2 hxb)

end RauzyN4.SurfaceCircleProductNeighborhood

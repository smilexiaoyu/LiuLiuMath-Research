import DifferentialGeometry.Topology.PiecewiseLinear.Bicollar
import DifferentialGeometry.Topology.BicollarNeighborhood

/-! Convert the permitted complete finite PL bicollar into a two-sided open
collar. This local proof keeps the literal inclusion and requires no
connectedness of the interior surface. -/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TerminalFinitePLCollar

set_option autoImplicit false
set_option Elab.async false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_twoSidedCollar_of_interior_surface
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    (hLK : L.space ⊆ K.space) (hBd : Disjoint L.space (boundaryComplex 3 K).space)
    (htwo : IsTwoSided (((↑) : K.space → E) ⁻¹' L.space))
    {U : Set E} (hU : U ∈ 𝓝ˢ[K.space] L.space) :
    ∃ c : ThreeManifold.TwoSidedCollar (Set.inclusion hLK),
      range (((↑) : K.space → E) ∘ c.toFun) ⊆ U := by
  let _ : CompactSpace L.space := isCompact_iff_compactSpace.mp (isPolyhedron_space L).isCompact
  obtain ⟨W, ρ, _, hWK, hWU, hWnhds, hρ, hzero⟩ := hK.exists_bicollar hL hLK hBd htwo hU
  have hWK' : W ⊆ K.space := hWK.trans sdiff_subset
  let q : L.space × Icc (-1 : ℝ) 1 ≃ₜ W :=
    (Homeomorph.Set.prod L.space (Icc (-1 : ℝ) 1)).symm.trans hρ.homeomorph
  let k : L.space × Icc (-1 : ℝ) 1 → K.space := Set.inclusion hWK' ∘ q
  have hk : _root_.Topology.IsEmbedding k :=
    (_root_.Topology.IsEmbedding.inclusion hWK').comp q.isEmbedding
  have hkzero : ∀ s : L.space, k (s, ⟨0, by norm_num⟩) = Set.inclusion hLK s := by
    intro s
    exact Subtype.ext (hzero s.val s.property)
  have hkrange : range k = ((↑) : K.space → E) ⁻¹' W := by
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
  have herange : range (Set.inclusion hLK) = ((↑) : K.space → E) ⁻¹' L.space := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact z.property
    · intro hy
      exact ⟨⟨y.val, hy⟩, rfl⟩
  have hknhds : range k ∈ 𝓝ˢ (range (Set.inclusion hLK)) := by
    rw [hkrange, herange]
    apply mem_nhdsSet_subtype_iff_nhdsSetWithin.mpr
    simpa only [Subtype.image_preimage_coe, inter_eq_right.mpr hWK',
      inter_eq_right.mpr hLK] using hWnhds
  obtain ⟨c, hc⟩ := exists_twoSidedCollar_of_closedInterval zero_lt_one k hk hkzero hknhds
  refine ⟨c, ?_⟩
  rintro y ⟨z, rfl⟩
  exact hWU (hkrange.subset (hc ⟨z, rfl⟩))

end RauzyN4.TerminalFinitePLCollar

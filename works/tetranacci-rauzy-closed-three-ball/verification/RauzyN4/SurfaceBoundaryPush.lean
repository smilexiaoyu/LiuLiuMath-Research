import RauzyN4.PinnedLoopCompatible
import RauzyN4.TerminalFinitePLCollar
import RauzyN4.TerminalCollarOrientation
import RauzyN4.CollarPositivePush

/-!
A positive-time push into the intrinsic interior of an actual compact
subsurface of a closed orientable finite PL surface.  All boundary
components, their pairwise disjoint bicollars, the collar orientation,
and the push are constructed from the two actual complexes.

The finite disjoint collar assembly below adapts the dimension-three
assembly in DifferentialGeometry.Topology.PiecewiseLinear.Bicollar
(Apache-2.0, DifferentialGeometry contributors) using the paid actual
circle bicollar theorem in the orientable two-dimensional ambient.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceBoundaryPush

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A possibly disconnected closed one-manifold has one actual
simultaneous finite PL bicollar in the same orientable surface. -/
theorem exists_bicollar_of_one_manifold
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    (hL : IsCombinatorialManifold 1 L) (hLK : L.space ⊆ K.space)
    {U : Set E} (hU : U ∈ 𝓝ˢ[K.space] L.space) :
    ∃ (W : Set E) (ρ : E × ℝ → E), IsPolyhedron W ∧ W ⊆ K.space ∧ W ⊆ U ∧
      W ∈ 𝓝ˢ[K.space] L.space ∧
      IsPLHomeomorphOn ρ (L.space ×ˢ Icc (-1 : ℝ) 1) W ∧
      ∀ x ∈ L.space, ρ (x, 0) = x := by
  let Idx := ConnectedComponents L.space
  let R : Idx → Geometry.SimplicialComplex ℝ E := connectedComponentComplex L
  letI : Finite Idx := finite_connectedComponents_space L
  letI (i : Idx) : Finite (R i).faces := (connectedComponentComplex_faces_finite L i).to_subtype
  have hcover : (⋃ i, (R i).space) = L.space := iUnion_connectedComponentComplex_space L
  have hsub (i : Idx) : (R i).space ⊆ L.space :=
    (subset_iUnion (fun j => (R j).space) i).trans hcover.subset
  have hdis : Pairwise fun i j => Disjoint (R i).space (R j).space :=
    pairwise_disjoint_connectedComponentComplex_space L
  have hfilters : Pairwise fun i j : Idx => Disjoint (𝓝ˢ (R i).space) (𝓝ˢ (R j).space) :=
    fun i j hij => disjoint_nhdsSet_nhdsSet (isPolyhedron_space (R i)).isClosed
      (isPolyhedron_space (R j)).isClosed (hdis hij)
  obtain ⟨V, hV, hVdis⟩ := hfilters.exists_mem_filter_of_disjoint
  have hlocal (i : Idx) : ∃ (W : Set E) (ρ : E × ℝ → E), IsPolyhedron W ∧
      W ⊆ K.space ∧ W ⊆ U ∩ V i ∧ W ∈ 𝓝ˢ[K.space] (R i).space ∧
      IsPLHomeomorphOn ρ ((R i).space ×ˢ Icc (-1 : ℝ) 1) W ∧
      ∀ x ∈ (R i).space, ρ (x, 0) = x := by
    have hRi : IsPLSphere 1 (R i).space := isPLSphere_one_of_edgeGraph_connected
      (R i) (hL.connectedComponentComplex i)
      (edgeGraph_connected_of_isConnected_space (R i)
        (isConnected_connectedComponentComplex_space L i))
    have hVi : V i ∈ 𝓝ˢ[K.space] (R i).space := Filter.mem_inf_of_left (hV i)
    exact hK.exists_bicollar_of_isPLSphere_one K hor hRi ((hsub i).trans hLK)
      (Filter.inter_mem (nhdsSetWithin_mono_left (hsub i) hU) hVi)
  choose W ρ hW hWK hWsub hWnhds hρ hcenter using hlocal
  have hPdis : Pairwise fun i j => Disjoint ((R i).space ×ˢ Icc (-1 : ℝ) 1)
      ((R j).space ×ˢ Icc (-1 : ℝ) 1) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hdis hij) hx.1 hy.1
  have hWdis : Pairwise fun i j => Disjoint (W i) (W j) := fun i j hij =>
    (hVdis hij).mono ((hWsub i).trans inter_subset_right) ((hWsub j).trans inter_subset_right)
  obtain ⟨rhoAll, hrhoAll, hrhoAllEq⟩ := exists_isPLHomeomorphOn_iUnion_of_pairwise_disjoint
    (fun i => (isPolyhedron_space (R i)).prod isHPolytope_Icc.isPolyhedron) hρ hPdis hWdis
  have hprod : (⋃ i, (R i).space ×ˢ Icc (-1 : ℝ) 1) = L.space ×ˢ Icc (-1 : ℝ) 1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact ⟨hsub i hi.1, hi.2⟩
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hz.1)
      exact mem_iUnion.mpr ⟨i, hi, hz.2⟩
  rw [hprod] at hrhoAll
  have hnhds : (⋃ i, W i) ∈ 𝓝ˢ[K.space] L.space := by
    choose O hO hRO hOW using fun i => mem_nhdsSetWithin.mp (hWnhds i)
    refine mem_nhdsSetWithin.mpr ⟨⋃ i, O i, isOpen_iUnion hO, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx)
      exact mem_iUnion.mpr ⟨i, hRO i hi⟩
    · rintro x ⟨hxO, hxK⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxO
      exact mem_iUnion.mpr ⟨i, hOW i ⟨hi, hxK⟩⟩
  refine ⟨⋃ i, W i, rhoAll, IsPolyhedron.iUnion hW, iUnion_subset hWK,
    iUnion_subset (fun i => (hWsub i).trans inter_subset_left), hnhds, hrhoAll, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm.subset hx)
  exact (hrhoAllEq i ⟨hi, by norm_num, by norm_num⟩).trans (hcenter i x hi)

/-- The finite PL collar is converted to an actual open collar of the
literal inclusion, with no connectedness assumption on the boundary. -/
theorem exists_open_collar
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    (hL : IsCombinatorialManifold 1 L) (hLK : L.space ⊆ K.space) :
    Nonempty (ThreeManifold.TwoSidedCollar (Set.inclusion hLK)) := by
  letI : CompactSpace L.space := isCompact_iff_compactSpace.mp (isPolyhedron_space L).isCompact
  obtain ⟨W, ρ, _, hWK, _, hWnhds, hρ, hzero⟩ :=
    exists_bicollar_of_one_manifold K L hK hor hL hLK (U := univ) Filter.univ_mem
  let q : L.space × Icc (-1 : ℝ) 1 ≃ₜ W :=
    (Homeomorph.Set.prod L.space (Icc (-1 : ℝ) 1)).symm.trans hρ.homeomorph
  let k : L.space × Icc (-1 : ℝ) 1 → K.space := Set.inclusion hWK ∘ q
  have hk : _root_.Topology.IsEmbedding k :=
    (_root_.Topology.IsEmbedding.inclusion hWK).comp q.isEmbedding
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
    simpa only [Subtype.image_preimage_coe, inter_eq_right.mpr hWK,
      inter_eq_right.mpr hLK] using hWnhds
  obtain ⟨c, _⟩ := exists_twoSidedCollar_of_closedInterval zero_lt_one k hk hkzero hknhds
  exact ⟨c⟩

/-- Every positive time enters the same subsurface minus its actual
boundary.  All points are fixed at time zero. -/
theorem exists_positive_push
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    (hA : IsCombinatorialManifoldWithBoundary 2 A) (hAK : A.space ⊆ K.space) :
    ∃ r : C(I × A.space, A.space), (∀ x, r (0, x) = x) ∧
      ∀ t : I, 0 < t.val → ∀ x, (r (t, x)).val ∉ (boundaryComplex 2 A).space := by
  let L := boundaryComplex 2 A
  letI : Finite L.faces := (boundaryComplex_faces_finite 2 A).to_subtype
  letI : CompactSpace L.space := isCompact_iff_compactSpace.mp (isPolyhedron_space L).isCompact
  have hL : IsCombinatorialManifold 1 L := isCombinatorialManifold_boundaryComplex A hA
  have hLK : L.space ⊆ K.space := (boundaryComplex_space_subset 2 A).trans hAK
  obtain ⟨c⟩ := exists_open_collar K L hK hor hL hLK
  let P : Set K.space := ((↑) : K.space → E) ⁻¹' A.space
  have hdis : Disjoint A.space (boundaryComplex 2 K).space := by
    apply disjoint_left.mpr
    intro x _ hx
    obtain ⟨face, hface, _⟩ := (boundaryComplex 2 K).mem_space_iff.mp hx
    rw [hK.boundaryComplex_faces_eq_empty K] at hface
    exact hface.elim
  have hfront : frontier P = ((↑) : K.space → E) ⁻¹' L.space :=
    frontier_preimage_space_eq_preimage_boundaryComplex K A
      hK.isCombinatorialManifoldWithBoundary hA hAK hdis
  have hrange : range (Set.inclusion hLK) = ((↑) : K.space → E) ⁻¹' L.space := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
  have hzero (q : L.space × ℝ) : c.toFun q ∈ frontier P ↔ q.2 = 0 := by
    rw [hfront, ← hrange]
    constructor
    · rintro ⟨x, hx⟩
      have heq := c.isOpenEmbedding_toFun.injective ((c.zero_eq x).trans hx)
      exact (congrArg Prod.snd heq).symm
    · intro hq
      rw [show q = (q.1, 0) from Prod.ext rfl hq, c.zero_eq]
      exact ⟨q.1, rfl⟩
  have hreg : closure (interior P) = P :=
    hK.isCombinatorialManifoldWithBoundary.closure_interior_preimage K A hA hAK
  obtain ⟨d, _, hside⟩ := TerminalCollarOrientation.exists_outward_collar c hreg hzero
  have hfrontsub : frontier P ⊆ range (Set.inclusion hLK) := by rw [hfront, hrange]
  let s : C(I × P, P) := CollarPositivePush.inwardMap d hfrontsub hside
  let j : P ≃ₜ A.space := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
    rw [Subtype.range_val]
    exact hAK)
  let u : C(I × A.space, I × P) :=
    ⟨fun q => (q.1, j.symm q.2), continuous_fst.prodMk (j.symm.continuous.comp continuous_snd)⟩
  let r : C(I × A.space, A.space) := (j : C(P, A.space)).comp (s.comp u)
  refine ⟨r, ?_, ?_⟩
  · intro x
    change j (s (0, j.symm x)) = x
    rw [show s (0, j.symm x) = j.symm x from
      CollarPositivePush.inwardMap_zero d hfrontsub hside (j.symm x), j.apply_symm_apply]
  · intro t ht x hx
    have hp := CollarPositivePush.inwardMap_positive d hfrontsub hside t ht (j.symm x)
    have hbd : (s (t, j.symm x)).val ∈ frontier P := by
      rw [hfront]
      exact hx
    exact hbd.2 hp

end RauzyN4.SurfaceBoundaryPush

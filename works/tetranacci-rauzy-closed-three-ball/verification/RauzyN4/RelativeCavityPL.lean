import RauzyN4.RelativeCavityHull
import RauzyN4.RelativeCavityBoundary
import RauzyN4.CleanCorePartitionProvider
import RauzyN4.FiniteFrontierPLManifold
import RauzyN4.ActualBoundaryComplexity
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies

/-! The relative cavity hull is an actual finite PL three-manifold. Its
whole boundary consists of a subfamily of the old literal boundary
components, so filling cavities never increases intrinsic boundary cost.

No geometric input beyond the old finite PL manifold and compact containing set is
assumed. In particular boundary-component matching is produced here.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeCavityPL
open ActualBoundaryComplexityGoal ActualBoundaryComplexity
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A complete outward collar of the old literal boundary in Euclidean
space, with the negative side equal to the old manifold side. -/
theorem exists_outward_boundary_collar
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hdim : Module.finrank ℝ E = 3) :
    ∃ c : ThreeManifold.TwoSidedCollar
        (Subtype.val : (boundaryComplex 3 K).space → E),
      ∀ p : (boundaryComplex 3 K).space × ℝ,
        c.toFun p ∈ K.space ↔ p.2 ≤ 0 := by
  let C : MixedCoreGoal.MultiCoreIn (univ : Set E) := {
    complex := K
    finite_faces := Set.toFinite K.faces
    manifold := hK
    inside := subset_univ _
  }
  obtain ⟨cU⟩ := ActualTerminalBoundaryCollar.exists_boundary_collar hdim isOpen_univ C
  let cE : ThreeManifold.TwoSidedCollar
      (Subtype.val : (boundaryComplex 3 K).space → E) := {
    toFun := fun p => (cU.toFun p).val
    isOpenEmbedding_toFun :=
      isOpen_univ.isOpenEmbedding_subtypeVal.comp cU.isOpenEmbedding_toFun
    zero_eq := fun b => congrArg Subtype.val (cU.zero_eq b)
  }
  have hfr : frontier K.space = (boundaryComplex 3 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK
  have hzero : ∀ p : (boundaryComplex 3 K).space × ℝ,
      cE.toFun p ∈ frontier K.space ↔ p.2 = 0 := by
    intro p
    constructor
    · intro hp
      let b : (boundaryComplex 3 K).space := ⟨cE.toFun p, hfr.subset hp⟩
      have hb : cE.toFun (b, 0) = cE.toFun p := cE.zero_eq b
      exact (congrArg Prod.snd (cE.isOpenEmbedding_toFun.injective hb)).symm
    · intro hp
      obtain ⟨b, t⟩ := p
      change t = 0 at hp
      subst t
      rw [cE.zero_eq b, hfr]
      exact b.property
  obtain ⟨c, -, hc⟩ := TerminalCollarOrientation.exists_outward_collar cE
    (ActualTerminalBoundaryCollar.closure_interior_carrier K hK hdim) hzero
  exact ⟨c, hc⟩

/-- The frontier of the relative filled set is precisely a subfamily of
the old complete boundary, with literal component carriers. -/
theorem frontier_eq_subfamily
    (W : Set E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hdim : Module.finrank ℝ E = 3) :
    ∃ q : ConnectedComponents (boundaryComplex 3 K).space → Prop,
      frontier (RelativeCavityHull.filled W K.space) =
        ⋃ j : {j : ConnectedComponents (boundaryComplex 3 K).space // q j},
          (connectedComponentComplex (boundaryComplex 3 K) j.val).space := by
  let B := boundaryComplex 3 K
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  letI : LocallyConnectedSpace B.space := locallyConnectedSpace_space B
  let A : ConnectedComponents B.space → Set B.space :=
    fun j => ConnectedComponents.mk ⁻¹' {j}
  have hAo : ∀ j, IsOpen (A j) := by
    intro j
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe j
    simpa only [A, connectedComponents_preimage_singleton] using
      (isOpen_connectedComponent : IsOpen (connectedComponent b))
  have hAc : ∀ j, IsPreconnected (A j) := by
    intro j
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe j
    simpa only [A, connectedComponents_preimage_singleton] using
      (isPreconnected_connectedComponent : IsPreconnected (connectedComponent b))
  have hAspace (j : ConnectedComponents B.space) :
      (Subtype.val : B.space → E) '' A j =
        (connectedComponentComplex B j).space :=
    (connectedComponentComplex_space B j).symm
  have hcover : frontier K.space =
      ⋃ j : ConnectedComponents B.space, (Subtype.val : B.space → E) '' A j := by
    simp_rw [hAspace]
    rw [iUnion_connectedComponentComplex_space]
    exact frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK
  obtain ⟨c, hc⟩ := exists_outward_boundary_collar K hK hdim
  let q : ConnectedComponents B.space → Prop := fun j =>
    ((Subtype.val : B.space → E) '' A j ∩
      frontier (RelativeCavityHull.filled W K.space)).Nonempty
  refine ⟨q, ?_⟩
  calc
    frontier (RelativeCavityHull.filled W K.space) =
        ⋃ j : {j : ConnectedComponents B.space // q j},
          (Subtype.val : B.space → E) '' A j.val :=
      RelativeCavityBoundary.frontier_subfamily K.space
        (fun a : ↥(Wᶜ) => a.val) (isPolyhedron_space K).isClosed
        c hc A hAo hAc hcover
    _ = ⋃ j : {j : ConnectedComponents B.space // q j},
        (connectedComponentComplex B j.val).space := by
      apply iUnion_congr
      intro j
      exact hAspace j.val

structure Filled (W : Set E) (K : Geometry.SimplicialComplex ℝ E) where
  complex : Geometry.SimplicialComplex ℝ E
  finite_faces : complex.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 3 complex
  space_eq : complex.space = RelativeCavityHull.filled W K.space
  boundaryEmbedding : ConnectedComponents (boundaryComplex 3 complex).space ↪
    ConnectedComponents (boundaryComplex 3 K).space
  boundary_eq : ∀ j,
    (connectedComponentComplex (boundaryComplex 3 complex) j).space =
      (connectedComponentComplex (boundaryComplex 3 K) (boundaryEmbedding j)).space

instance Filled.finite {W : Set E} {K : Geometry.SimplicialComplex ℝ E}
    (R : Filled W K) : Finite R.complex.faces := R.finite_faces.to_subtype

/-- Production of a genuine finite PL manifold with the exact cavity-hull
carrier and an injective identification of all its boundary components. -/
theorem exists_filled
    (W : Set E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : Module.finrank ℝ E = 3) (hW : IsCompact W)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKW : K.space ⊆ W) :
    Nonempty (Filled W K) := by
  let B := boundaryComplex 3 K
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  letI : Finite (ConnectedComponents B.space) := finite_connectedComponents_space B
  obtain ⟨q, hfront⟩ := frontier_eq_subfamily W K hK hdim
  let J := {j : ConnectedComponents B.space // q j}
  let L : J → Geometry.SimplicialComplex ℝ E :=
    fun j => connectedComponentComplex B j.val
  letI : ∀ j : J, Finite (L j).faces :=
    fun j => (connectedComponentComplex_faces_finite B j.val).to_subtype
  have hLm : ∀ j : J, IsCombinatorialManifold 2 (L j) :=
    fun j => (isCombinatorialManifold_boundaryComplex K hK).connectedComponentComplex j.val
  have hLc : ∀ j : J, IsConnected (L j).space :=
    fun j => isConnected_connectedComponentComplex_space B j.val
  have hLp : ∀ j : J, IsPolyhedron (L j).space :=
    fun j => isPolyhedron_space (L j)
  have hLd : Pairwise fun i j : J => Disjoint (L i).space (L j).space := by
    intro i j hij
    exact pairwise_disjoint_connectedComponentComplex_space B
      (fun h => hij (Subtype.ext h))
  let H := RelativeCavityHull.filled W K.space
  have hHc : IsCompact H :=
    RelativeCavityHull.compact W K.space hW (isPolyhedron_space K).isClosed hKW
  have hHr : closure (interior H) = H :=
    RelativeCavityHull.regular W K.space (isPolyhedron_space K).isClosed
      (ActualTerminalBoundaryCollar.closure_interior_carrier K hK hdim)
  have hHp : IsPolyhedron H := by
    have hfrp : IsPolyhedron (frontier H) := by
      rw [hfront]
      exact IsPolyhedron.iUnion hLp
    have he : frontier (interior H) = frontier H := by
      rw [frontier, hHr, interior_interior, frontier, hHc.isClosed.closure_eq]
    have h := isPolyhedron_closure_of_isPolyhedron_frontier isOpen_interior
      (hHc.isBounded.subset interior_subset) (he.symm ▸ hfrp)
    exact hHr ▸ h
  obtain ⟨R, hRf, hR⟩ := hHp.exists_simplicialComplex
  letI : Finite R.faces := hRf.to_subtype
  have hreg : closure (interior R.space) = R.space := by
    rw [hR]
    exact hHr
  have hfr : frontier R.space = ⋃ j : J, (L j).space := by
    rw [hR]
    exact hfront
  have hm : IsCombinatorialManifoldWithBoundary 3 R :=
    FiniteFrontierPLManifold.manifold_of_finite_frontiers R L hLm hdim hreg hfr hLd
  have hB : (boundaryComplex 3 R).space = ⋃ j : J, (L j).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim R hm, hfr]
  obtain ⟨e, he⟩ :=
    CleanCorePartitionProvider.exists_equiv_connectedComponents_of_finite_partition
      (boundaryComplex 3 R) (fun j : J => (L j).space) hLc
      (fun j => (hLp j).isClosed) hLd hB
  let f : ConnectedComponents (boundaryComplex 3 R).space ↪
      ConnectedComponents B.space := {
    toFun := fun j => (e.symm j).val
    inj' := fun _ _ h => e.symm.injective (Subtype.ext h)
  }
  have hf : ∀ j,
      (connectedComponentComplex (boundaryComplex 3 R) j).space =
        (connectedComponentComplex B (f j)).space := by
    intro j
    change (connectedComponentComplex (boundaryComplex 3 R) j).space = (L (e.symm j)).space
    simpa only [Equiv.apply_symm_apply] using he (e.symm j)
  exact ⟨⟨R, hRf, hm, hR, f, hf⟩⟩

/-- Intrinsic squared-Betti cost decreases weakly: the produced embedding
identifies every new boundary component with an unchanged literal old one. -/
theorem Filled.complexity_le {W : Set E}
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] (R : Filled W K) :
    boundaryComplexity R.complex ≤ boundaryComplexity K := by
  let B := boundaryComplex 3 K
  let D := boundaryComplex 3 R.complex
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  letI : Finite D.faces := (boundaryComplex_faces_finite 3 R.complex).to_subtype
  letI : Finite (ConnectedComponents B.space) := finite_connectedComponents_space B
  letI : Finite (ConnectedComponents D.space) := finite_connectedComponents_space D
  letI : Fintype (ConnectedComponents B.space) := Fintype.ofFinite _
  letI : Fintype (ConnectedComponents D.space) := Fintype.ofFinite _
  calc
    boundaryComplexity R.complex =
        ∑ j : ConnectedComponents D.space, pieceCost (connectedComponentComplex D j).space := rfl
    _ = ∑ j ∈ Finset.univ.map R.boundaryEmbedding,
        pieceCost (connectedComponentComplex B j).space := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg pieceCost (R.boundary_eq j)
    _ ≤ ∑ j : ConnectedComponents B.space,
        pieceCost (connectedComponentComplex B j).space :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    _ = boundaryComplexity K := rfl

theorem Filled.connected {W : Set E}
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (R : Filled W K) (hK : IsConnected K.space) : IsConnected R.complex.space := by
  rw [R.space_eq]
  exact RelativeCavityHull.connected W K.space (isPolyhedron_space K).isClosed hK

end RauzyN4.RelativeCavityPL

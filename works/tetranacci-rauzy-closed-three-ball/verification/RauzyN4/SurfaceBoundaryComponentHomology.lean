import RauzyN4.SurfaceBoundaryChainSupport

/-!
An actual boundary component of a connected finite surface injects on
first field homology whenever another boundary component exists.
The proof reflects actual normalized-chain fillings using the finite
dual-graph propagation theorem and then transports the literal
inclusion to singular homology by its natural geometric comparison.
-/

noncomputable section
open Set Topology Classical CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.SimplicialComplex

namespace RauzyN4.SurfaceBoundaryComponentHomology

open OrderedChainInclusion SurfaceBoundaryChainSupport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {k : Type} [Field k]

theorem homologyMap_one_injective_of_cycle_filling_reflection
    {C D : ChainComplex (ModuleCat k) ℕ} (φ : C ⟶ D)
    (hreflect : ∀ c : C.X 1, (C.d 1 0) c = 0 →
      (∃ d : D.X 2, (D.d 2 1) d = φ.f 1 c) → c = 0) :
    Function.Injective (_root_.HomologicalComplex.homologyMap φ 1) := by
  let ψ := (_root_.HomologicalComplex.shortComplexFunctor'
    (ModuleCat k) (ComplexShape.down ℕ) 2 1 0).map φ
  have hinj : Function.Injective (ShortComplex.homologyMap ψ) := by
    intro x y hxy
    obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective (C.sc' 2 1 0) x
    obtain ⟨d, rfl⟩ := moduleHomologyClass_surjective (C.sc' 2 1 0) y
    rw [moduleHomologyClass_map, moduleHomologyClass_map] at hxy
    obtain ⟨w, hw⟩ := (moduleHomologyClass_eq_iff (D.sc' 2 1 0) _ _).mp hxy
    have hz : c.val - d.val = 0 := by
      apply hreflect (c.val - d.val)
      · change (ModuleCat.Hom.hom (C.sc' 2 1 0).g) (c.val - d.val) = 0
        exact (c - d).property
      · refine ⟨w, ?_⟩
        change (D.d 2 1) w = φ.f 1 c.val - φ.f 1 d.val at hw
        simpa only [map_sub] using hw
    exact congrArg (moduleHomologyClass (C.sc' 2 1 0))
      (Subtype.ext (sub_eq_zero.mp hz))
  let e := _root_.HomologicalComplex.homologyFunctorIso' (ModuleCat k)
    (ComplexShape.down ℕ) 2 1 0 (by simp) (by simp)
  have hcomm (z : C.homology 1) :
      (D.homologyIsoSc' 2 1 0 (by simp) (by simp)).hom
        (_root_.HomologicalComplex.homologyMap φ 1 z) =
      ShortComplex.homologyMap ψ
        ((C.homologyIsoSc' 2 1 0 (by simp) (by simp)).hom z) := by
    exact ConcreteCategory.congr_hom (e.hom.naturality φ) z
  intro x y hxy
  apply (C.homologyIsoSc' 2 1 0 (by simp) (by simp)).toLinearEquiv.injective
  apply hinj
  exact (hcomm x).symm.trans ((congrArg
    (D.homologyIsoSc' 2 1 0 (by simp) (by simp)).hom hxy).trans (hcomm y))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem boundaryComplex_eq_canonical
    (d : DecidableEq E) (n : ℕ) (K : Geometry.SimplicialComplex ℝ E) :
    @boundaryComplex E _ _ d n K = @boundaryComplex E _ _ (Classical.decEq E) n K := by
  exact congrArg (fun d' : DecidableEq E => @boundaryComplex E _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq E))

section Ordered

variable [LinearOrder E]

theorem normalized_homology_injective_of_proper_boundary_subcomplex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hconn : _root_.IsPreconnected K.space)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hLB : L.faces ⊆ (boundaryComplex 2 K).faces)
    (e : Edge K) (heb : e.1 ∈ (boundaryComplex 2 K).faces) (heL : e.1 ∉ L.faces) :
    Function.Injective (_root_.HomologicalComplex.homologyMap
      (_root_.SSet.normalizedChainComplexMap
        (orderedInclusion (hLB.trans (boundaryComplex_faces_subset 2 K)))
        (ModuleCat.of k k)) 1) := by
  let hLK : L ≤ K := hLB.trans (boundaryComplex_faces_subset 2 K)
  let C := (orderedSimplicialSet L.toPreAbstractSimplicialComplex).normalizedChainComplex
    (ModuleCat.of k k)
  let D := (orderedSimplicialSet K.toPreAbstractSimplicialComplex).normalizedChainComplex
    (ModuleCat.of k k)
  let φ : C ⟶ D := _root_.SSet.normalizedChainComplexMap
    (orderedInclusion hLK) (ModuleCat.of k k)
  apply homologyMap_one_injective_of_cycle_filling_reflection φ
  intro c hc hfill
  obtain ⟨d, hd⟩ := hfill
  let z : TopFace K → k :=
    orderedNormalizedChainEquiv (k := k) K.toPreAbstractSimplicialComplex 2 d
  have hcoord : orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex 1 z =
      extendCoefficients hLK 1
        (orderedNormalizedChainEquiv (k := k) L.toPreAbstractSimplicialComplex 1 c) := by
    rw [← normalized_inclusion_coordinates]
    change orderedNormalizedChainEquiv (k := k) K.toPreAbstractSimplicialComplex 1
        ((D.d 2 1) ((orderedNormalizedChainEquiv (k := k)
          K.toPreAbstractSimplicialComplex 2).symm z)) =
      orderedNormalizedChainEquiv (k := k) K.toPreAbstractSimplicialComplex 1 (φ.f 1 c)
    dsimp only [z]
    rw [LinearEquiv.symm_apply_apply, hd]
  have hz : z = 0 :=
    topChain_eq_zero_of_boundary_supported_on_proper_subcomplex K hK hconn L
      hLB e heb heL z (by
        intro f hf
        rw [hcoord]
        have hf' : f.1 ∉ L.toPreAbstractSimplicialComplex := hf
        simp only [extendCoefficients, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hf'])
  have hd0 : d = 0 := by
    apply (orderedNormalizedChainEquiv (k := k) K.toPreAbstractSimplicialComplex 2).injective
    rw [map_zero]
    exact hz
  apply normalized_inclusion_injective hLK 1
  change φ.f 1 c = φ.f 1 0
  rw [← hd, hd0, map_zero, map_zero]

end Ordered

def boundaryComponentInclusion
    (K : Geometry.SimplicialComplex ℝ E)
    (c : ConnectedComponents (boundaryComplex 2 K).space) :
    C((connectedComponentComplex (boundaryComplex 2 K) c).space, K.space) := by
  let B := boundaryComplex 2 K
  have hLB : (connectedComponentComplex B c).faces ⊆ B.faces :=
    restrict_faces_subset B _
  exact ⟨Set.inclusion ((space_mono_of_faces_subset hLB).trans
      (boundaryComplex_space_subset 2 K)), continuous_inclusion _⟩

/-- The missing edge is obtained from the other actual component of
the original manifold boundary.  Both component complexes are literal
restrictions of the original finite boundary triangulation. -/
theorem boundary_component_homologyMap_injective
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hconn : _root_.IsPreconnected K.space)
    (c d : ConnectedComponents (boundaryComplex 2 K).space) (hcd : c ≠ d) :
    Function.Injective
      (((singularHomologyFunctor (ModuleCat k) 1).obj (ModuleCat.of k k)).map
        (TopCat.ofHom (boundaryComponentInclusion K c))) := by
  letI : LinearOrder E := linearOrderOfSTO WellOrderingRel
  letI : DecidableEq E := Classical.decEq E
  let B := boundaryComplex 2 K
  let L := connectedComponentComplex B c
  let T := connectedComponentComplex B d
  letI : Finite B.faces := (boundaryComplex_faces_finite 2 K).to_subtype
  letI : Finite L.faces := (connectedComponentComplex_faces_finite B c).to_subtype
  letI : Finite T.faces := (connectedComponentComplex_faces_finite B d).to_subtype
  have hB : IsCombinatorialManifold 1 B := isCombinatorialManifold_boundaryComplex K hK
  have hT : IsCombinatorialManifold 1 T := hB.connectedComponentComplex d
  have hLB : L.faces ⊆ B.faces := restrict_faces_subset B _
  have hTB : T.faces ⊆ B.faces := restrict_faces_subset B _
  obtain ⟨x, hx⟩ := (isConnected_connectedComponentComplex_space B d).nonempty
  obtain ⟨s, hs, _⟩ := T.mem_space_iff.mp hx
  obtain ⟨e, he, _, hecard⟩ := hT.isCombinatorialManifoldWithBoundary.exists_face_superset_card_eq hs
  have heB : e ∈ B.faces := hTB he
  have heL : e ∉ L.faces := by
    intro hel
    obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces he
    have hvL : v ∈ L.space := L.convexHull_subset_space hel (subset_convexHull ℝ _ hv)
    have hvT : v ∈ T.space := T.convexHull_subset_space he (subset_convexHull ℝ _ hv)
    exact Set.disjoint_left.mp (pairwise_disjoint_connectedComponentComplex_space B hcd) hvL hvT
  let eK : Edge K := ⟨e, boundaryComplex_faces_subset 2 K heB, hecard⟩
  have hi := normalized_homology_injective_of_proper_boundary_subcomplex
    (k := k) K hK hconn L (by
      simpa only [boundaryComplex_eq_canonical] using hLB) eK (by
      simpa only [boundaryComplex_eq_canonical] using heB) heL
  have hgeo := geometric_homologyMap_injective_of_normalized_injective
    (k := k) (hLB.trans (boundaryComplex_faces_subset 2 K)) 1 hi
  exact hgeo

end RauzyN4.SurfaceBoundaryComponentHomology

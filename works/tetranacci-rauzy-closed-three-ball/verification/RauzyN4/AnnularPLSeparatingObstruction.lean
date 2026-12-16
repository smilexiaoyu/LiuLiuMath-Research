import RauzyN4.AnnularSeparatingCollarObstruction

/-!
Actual transfer of nonseparation to the early PL circle.
The separating surface pair is constructed from the paid finite PL
surface theorem.  Its literal regular closed cover in the original
surface is then proved, and the actual collar exponent obstruction
contradicts original whole-space fundamental-group surjectivity.

The elementary closure transport below follows the generic argument in
SurfaceCutKernel (DifferentialGeometry contributors, Apache 2.0), with
its dimension parameter specialized to the actual surface.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularPLSeparatingObstruction

open AnnularTwoComponentCover

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem closure_preimage_sdiff_of_boundary_intersection
    {K A : Geometry.SimplicialComplex ℝ E} [Finite A.faces]
    (hA : IsCombinatorialManifoldWithBoundary 2 A)
    {T : Set E} (hT : A.space ∩ T ⊆ (boundaryComplex 2 A).space)
    (hAK : A.space ⊆ K.space) :
    closure (((↑) : K.space → E) ⁻¹' (A.space \ T)) =
      ((↑) : K.space → E) ⁻¹' A.space := by
  have hsub : A.space \ (boundaryComplex 2 A).space ⊆ A.space \ T :=
    fun _ hx => ⟨hx.1, fun h => hx.2 (hT ⟨hx.1, h⟩)⟩
  have hcl : closure (A.space \ T) = A.space :=
    Subset.antisymm (closure_minimal sdiff_subset (isPolyhedron_space A).isClosed)
      (hA.space_subset_closure_sdiff_boundaryComplex_space.trans (closure_mono hsub))
  rw [_root_.Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
    Subtype.image_preimage_coe, inter_eq_right.mpr (sdiff_subset.trans hAK), hcl]

/-- The actual early circle cannot separate the actual early surface.
Neither a pre-existing separating pair, nor its regular closed cover,
nor source-piece homotopies are inputs. -/
theorem isPreconnected_complement_of_actual_core_trace_and_surjectivity_withBoundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space)
    {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space)
    (c : ThreeManifold.TwoSidedCollar (Set.inclusion hJK))
    {X : Type} [TopologicalSpace X] (D : Data X)
    (pU : Path (D.pointU false) (D.pointU true))
    (pV : Path (D.pointV false) (D.pointV true))
    (f : C(K.space, X)) (M : Set X)
    (htrace : f ⁻¹' M = range (Set.inclusion hJK))
    (hcut : Mᶜ ⊆ D.U) (j : J)
    (hsurj : Function.Surjective (FundamentalGroup.map f (Set.inclusion hJK j))) :
    IsPreconnected (K.space \ J) := by
  by_contra hsep
  obtain ⟨A, B, hAfin, hBfin, hA, hB, hAo, hBo, hAc, hBc,
      hcover, hmeet, hAbd, hBbd, _⟩ :=
    hK.exists_manifold_pair_of_separating_circle K hor hconn hJ hJK hBd hsep
  letI : Finite A.faces := hAfin.to_subtype
  letI : Finite B.faces := hBfin.to_subtype
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isPolyhedron.isCompact
  letI : PathConnectedSpace J := isPathConnected_iff_pathConnectedSpace.mp hJ.isPathConnected_one
  let P : Set K.space := ((↑) : K.space → E) ⁻¹' A.space
  let Q : Set K.space := ((↑) : K.space → E) ⁻¹' B.space
  have hAK : A.space ⊆ K.space := subset_union_left.trans hcover.subset
  have hBK : B.space ⊆ K.space := subset_union_right.trans hcover.subset
  have hPcl : closure (P \ Q) = P := by
    change closure (((↑) : K.space → E) ⁻¹' (A.space \ B.space)) =
      ((↑) : K.space → E) ⁻¹' A.space
    exact closure_preimage_sdiff_of_boundary_intersection hA
      (hmeet.subset.trans (subset_union_left.trans hAbd.symm.subset)) hAK
  have hQcl : closure (Q \ P) = Q := by
    change closure (((↑) : K.space → E) ⁻¹' (B.space \ A.space)) =
      ((↑) : K.space → E) ⁻¹' B.space
    exact closure_preimage_sdiff_of_boundary_intersection hB
      (((inter_comm B.space A.space).trans hmeet).subset.trans
        (subset_union_left.trans hBbd.symm.subset)) hBK
  let eP : P ≃ₜ A.space :=
    _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
      rw [Subtype.range_val]
      exact hAK)
  let eQ : Q ≃ₜ B.space :=
    _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
      rw [Subtype.range_val]
      exact hBK)
  letI : PathConnectedSpace A.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace A hAc)
  letI : PathConnectedSpace B.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace B hBc)
  letI : PathConnectedSpace P := eP.symm.surjective.pathConnectedSpace eP.symm.continuous
  letI : PathConnectedSpace Q := eQ.symm.surjective.pathConnectedSpace eQ.symm.continuous
  have hPQ : P ∪ Q = univ := by
    change ((↑) : K.space → E) ⁻¹' A.space ∪ ((↑) : K.space → E) ⁻¹' B.space = univ
    rw [← preimage_union, hcover, Subtype.coe_preimage_self]
  have hPQmeet : P ∩ Q = range (Set.inclusion hJK) := by
    change ((↑) : K.space → E) ⁻¹' A.space ∩ ((↑) : K.space → E) ⁻¹' B.space = _
    rw [← preimage_inter, hmeet, Set.range_inclusion]
    rfl
  exact (AnnularSeparatingCollarObstruction.not_surjective_of_separating_exact_core_trace
    c D pU pV hPQ hPQmeet hPcl hQcl
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
    f M htrace hcut j) hsurj


/-- The previous closed-surface interface is retained as a specialization
of the actual boundary-surface argument. -/
theorem isPreconnected_complement_of_actual_core_trace_and_surjectivity
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space)
    {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (c : ThreeManifold.TwoSidedCollar (Set.inclusion hJK))
    {X : Type} [TopologicalSpace X] (D : Data X)
    (pU : Path (D.pointU false) (D.pointU true))
    (pV : Path (D.pointV false) (D.pointV true))
    (f : C(K.space, X)) (M : Set X)
    (htrace : f ⁻¹' M = range (Set.inclusion hJK))
    (hcut : Mᶜ ⊆ D.U) (j : J)
    (hsurj : Function.Surjective (FundamentalGroup.map f (Set.inclusion hJK j))) :
    IsPreconnected (K.space \ J) := by
  have hBd : (boundaryComplex 2 K).space = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨s, hs, _⟩ := (boundaryComplex 2 K).mem_space_iff.mp hx
    rw [hK.boundaryComplex_faces_eq_empty K] at hs
    exact hs.elim
  apply isPreconnected_complement_of_actual_core_trace_and_surjectivity_withBoundary
    K hK.isCombinatorialManifoldWithBoundary hor hconn hJ hJK _
    c D pU pV f M htrace hcut j hsurj
  rw [hBd]
  exact disjoint_empty J

end RauzyN4.AnnularPLSeparatingObstruction

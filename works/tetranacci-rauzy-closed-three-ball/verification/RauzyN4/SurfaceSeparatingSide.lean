import RauzyN4.PinnedLoopCompatible

/-!
A separating interior polygon in an orientable finite surface with
connected or empty old boundary bounds an actual finite side whose
entire boundary is that polygon.  The side is selected from the actual
finite separating pair, without changing the original carrier.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceSeparatingSide

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem subset_one_of_closed_pair
    {X : Type*} [TopologicalSpace X] {S A B : Set X}
    (hS : IsPreconnected S) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : S ⊆ A ∪ B) (hdisj : Disjoint S (A ∩ B)) :
    S ⊆ A ∨ S ⊆ B := by
  by_cases hSA : S ⊆ A
  · exact Or.inl hSA
  · right
    obtain ⟨y, hyS, hyA⟩ := not_subset.mp hSA
    have hyB : y ∈ B := (hcover hyS).resolve_left hyA
    intro x hxS
    by_contra hxB
    have hxA : x ∈ A := (hcover hxS).resolve_right hxB
    obtain ⟨z, hzS, hzAB⟩ := (isPreconnected_closed_iff.mp hS)
      A B hA hB hcover ⟨x, hxS, hxA⟩ ⟨y, hyS, hyB⟩
    exact Set.disjoint_left.mp hdisj hzS hzAB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The selected side is a genuine finite connected orientable
two-manifold in the original ambient space.  Its boundary is literally
the chosen polygon, and it avoids all of the original boundary. -/
theorem exists_side_with_only_circle_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hor : IsOrientable 2 K) (hconn : IsPreconnected K.space)
    (hbdconn : IsPreconnected (boundaryComplex 2 K).space)
    {J : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space)
    (hsep : ¬IsPreconnected (K.space \ J)) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI : Finite R.faces := hRfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 R ∧ IsOrientable 2 R ∧
      IsConnected R.space ∧ R.space ⊆ K.space ∧
      (boundaryComplex 2 R).space = J ∧
      Disjoint R.space (boundaryComplex 2 K).space := by
  obtain ⟨A, B, hAfin, hBfin, hA, hB, hAo, hBo, hAc, hBc,
      hcover, hmeet, hAbd, hBbd, _⟩ :=
    hK.exists_manifold_pair_of_separating_circle K hor hconn hJ hJK hBd hsep
  letI : Finite A.faces := hAfin.to_subtype
  letI : Finite B.faces := hBfin.to_subtype
  have hbdcover : (boundaryComplex 2 K).space ⊆ A.space ∪ B.space := by
    rw [hcover]
    exact boundaryComplex_space_subset 2 K
  have hbddisj : Disjoint (boundaryComplex 2 K).space (A.space ∩ B.space) := by
    rw [hmeet]
    exact hBd.symm
  rcases subset_one_of_closed_pair hbdconn (isPolyhedron_space A).isClosed
      (isPolyhedron_space B).isClosed hbdcover hbddisj with hbdA | hbdB
  · have hBdisj : Disjoint B.space (boundaryComplex 2 K).space := by
      apply Set.disjoint_left.mpr
      intro x hxB hxbd
      exact Set.disjoint_left.mp hBd (hmeet.subset ⟨hbdA hxbd, hxB⟩) hxbd
    refine ⟨B, hBfin, hB, hBo, hBc,
      subset_union_right.trans hcover.subset, ?_, hBdisj⟩
    rw [hBbd, hBdisj.inter_eq, union_empty]
  · have hAdisj : Disjoint A.space (boundaryComplex 2 K).space := by
      apply Set.disjoint_left.mpr
      intro x hxA hxbd
      exact Set.disjoint_left.mp hBd (hmeet.subset ⟨hxA, hbdB hxbd⟩) hxbd
    refine ⟨A, hAfin, hA, hAo, hAc,
      subset_union_left.trans hcover.subset, ?_, hAdisj⟩
    rw [hAbd, hAdisj.inter_eq, union_empty]

end RauzyN4.SurfaceSeparatingSide

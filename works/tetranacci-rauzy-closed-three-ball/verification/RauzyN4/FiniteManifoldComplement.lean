import RauzyN4.PinnedLoopCompatible

/-!
Actual finite PL complements of same-dimensional submanifolds with
an actual finite surface as boundary trace.  The complementary
complex, its boundary and both literal interfaces are constructed.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.FiniteManifoldComplement

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

private theorem closed_surface_boundary_empty
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces] (hB : IsCombinatorialManifold 2 B) :
    (boundaryComplex 2 B).space = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨s, hs, _⟩ := (boundaryComplex 2 B).mem_space_iff.mp hx
  have hfaces : (boundaryComplex 2 B).faces = ∅ := by
    simpa only [boundaryComplex_eq_canonical] using hB.boundaryComplex_faces_eq_empty B
  rw [hfaces] at hs
  exact hs

/-- The two actual interfaces of a finite manifold complement.
Their equalities follow from the intrinsic boundary formula, not
from an assumed collar or transversality chart. -/
theorem actual_interfaces
    (N W R Q : Geometry.SimplicialComplex ℝ E)
    [Finite N.faces] [Finite W.faces] [Finite R.faces] [Finite Q.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hW : IsCombinatorialManifoldWithBoundary 3 W)
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hQ : IsCombinatorialManifoldWithBoundary 2 Q)
    (hWN : W.space ⊆ N.space) (hRsp : R.space = closure (N.space \ W.space))
    (htrace : W.space ∩ (boundaryComplex 3 N).space = Q.space) :
    W.space ∩ R.space =
      closure ((boundaryComplex 3 W).space \ (boundaryComplex 3 N).space) ∧
    R.space ∩ (boundaryComplex 3 N).space =
      closure ((boundaryComplex 3 N).space \ Q.space) := by
  let B := boundaryComplex 3 W
  let D := boundaryComplex 3 N
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 W).to_subtype
  letI : Finite D.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex W hW
  have hD : IsCombinatorialManifold 2 D := isCombinatorialManifold_boundaryComplex N hN
  have hBW : B.space ⊆ W.space := boundaryComplex_space_subset 3 W
  have hDN : D.space ⊆ N.space := boundaryComplex_space_subset 3 N
  have hQW : Q.space ⊆ W.space := fun _ hx => (htrace.symm.subset hx).1
  have hQD : Q.space ⊆ D.space := fun _ hx => (htrace.symm.subset hx).2
  have hQB : Q.space ⊆ B.space := fun _ hx =>
    inter_boundaryComplex_space_subset_of_subset N W hN hW hWN ⟨hQW hx, hQD hx⟩
  have hQbdB : Disjoint Q.space (boundaryComplex 2 B).space := by
    rw [closed_surface_boundary_empty B hB]
    exact disjoint_empty _
  have hQbdD : Disjoint Q.space (boundaryComplex 2 D).space := by
    rw [closed_surface_boundary_empty D hD]
    exact disjoint_empty _
  have hQBfront : Q.space ∩ closure (B.space \ Q.space) = (boundaryComplex 2 Q).space :=
    inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary B Q
      hB.isCombinatorialManifoldWithBoundary hQ hQB hQbdB
  have hQDfront : Q.space ∩ closure (D.space \ Q.space) = (boundaryComplex 2 Q).space :=
    inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary D Q
      hD.isCombinatorialManifoldWithBoundary hQ hQD hQbdD
  have hdiffB : B.space \ Q.space = B.space \ D.space := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxQ⟩
      exact ⟨hxB, fun hxD => hxQ (htrace.subset ⟨hBW hxB, hxD⟩)⟩
    · rintro x ⟨hxB, hxD⟩
      exact ⟨hxB, fun hxQ => hxD (hQD hxQ)⟩
  have hdiffD : D.space \ W.space = D.space \ Q.space := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxW⟩
      exact ⟨hxD, fun hxQ => hxW (hQW hxQ)⟩
    · rintro x ⟨hxD, hxQ⟩
      exact ⟨hxD, fun hxW => hxQ (htrace.subset ⟨hxW, hxD⟩)⟩
  have hRN : R.space ⊆ N.space := by
    rw [hRsp]
    exact closure_minimal sdiff_subset (isPolyhedron_space N).isClosed
  have hRboundary : (boundaryComplex 3 R).space =
      closure (D.space \ Q.space) ∪ closure (B.space \ Q.space) := by
    have h := boundaryComplex_space_of_closure_sdiff N W R hN hW hWN hR hRsp
    change (boundaryComplex 3 R).space = closure (D.space \ W.space) ∪
      closure (B.space \ D.space) at h
    rwa [hdiffD, ← hdiffB] at h
  have hseamB : W.space ∩ R.space ⊆ B.space := by
    rw [hRsp]
    exact inter_closure_sdiff_subset_boundaryComplex N W hN hW hWN
  have hnew : W.space ∩ R.space = closure (B.space \ Q.space) := by
    apply Subset.antisymm
    · rintro x ⟨hxW, hxR⟩
      have hxB := hseamB ⟨hxW, hxR⟩
      by_cases hxD : x ∈ D.space
      · have hxQ := htrace.subset ⟨hxW, hxD⟩
        have hxRbd := inter_boundaryComplex_space_subset_of_subset N R hN hR hRN ⟨hxR, hxD⟩
        rcases hRboundary.subset hxRbd with hOld | hNew
        · exact (hQBfront.symm.subset (hQDfront.subset ⟨hxQ, hOld⟩)).2
        · exact hNew
      · exact subset_closure ⟨hxB, fun hxQ => hxD (hQD hxQ)⟩
    · apply closure_minimal _ ((isPolyhedron_space W).isClosed.inter (isPolyhedron_space R).isClosed)
      rintro x ⟨hxB, hxQ⟩
      have hxW := hBW hxB
      have hxD : x ∉ D.space := fun hxD => hxQ (htrace.subset ⟨hxW, hxD⟩)
      refine ⟨hxW, ?_⟩
      by_contra hxR
      have hxnot : x ∉ closure (N.space \ W.space) := by rwa [← hRsp]
      have hnhds : W.space ∈ 𝓝[N.space] x := by
        have hO := isClosed_closure.isOpen_compl.mem_nhds hxnot
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with y hyN hyO
        by_contra hyW
        exact hyO (subset_closure ⟨hyN, hyW⟩)
      exact hxD ((mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin N W hN hW hWN hxW hnhds).mp hxB)
  constructor
  · simpa only [hdiffB] using hnew
  · change R.space ∩ D.space = closure (D.space \ Q.space)
    apply Subset.antisymm
    · rintro x ⟨hxR, hxD⟩
      by_cases hxW : x ∈ W.space
      · have hxQ := htrace.subset ⟨hxW, hxD⟩
        have hxNew := hnew.subset ⟨hxW, hxR⟩
        exact (hQDfront.symm.subset (hQBfront.subset ⟨hxQ, hxNew⟩)).2
      · exact subset_closure (hdiffD.subset ⟨hxD, hxW⟩)
    · apply closure_minimal _ ((isPolyhedron_space R).isClosed.inter (isPolyhedron_space D).isClosed)
      rintro x ⟨hxD, hxQ⟩
      refine ⟨?_, hxD⟩
      rw [hRsp]
      exact subset_closure ⟨hDN hxD, fun hxW => hxQ (htrace.subset ⟨hxW, hxD⟩)⟩

/-- Manufacture the actual finite complementary three-manifold by
a compatible subdivision.  The input surface `Q` is precisely the
actual trace of the removed region on the original boundary. -/
theorem exists_actual_complement
    (N W Q : Geometry.SimplicialComplex ℝ E)
    [Finite N.faces] [Finite W.faces] [Finite Q.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hW : IsCombinatorialManifoldWithBoundary 3 W)
    (hQ : IsCombinatorialManifoldWithBoundary 2 Q)
    (hWN : W.space ⊆ N.space)
    (htrace : W.space ∩ (boundaryComplex 3 N).space = Q.space) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifoldWithBoundary 3 R ∧
      R.space = closure (N.space \ W.space) ∧ R.space ⊆ N.space ∧
      W.space ∪ R.space = N.space ∧
      W.space ∩ R.space =
        closure ((boundaryComplex 3 W).space \ (boundaryComplex 3 N).space) ∧
      R.space ∩ (boundaryComplex 3 N).space =
        closure ((boundaryComplex 3 N).space \ Q.space) ∧
      (boundaryComplex 3 R).space =
        closure ((boundaryComplex 3 N).space \ W.space) ∪
          closure ((boundaryComplex 3 W).space \ (boundaryComplex 3 N).space) := by
  obtain ⟨T, hTN, hTfin, hATspace⟩ :=
    exists_isSubdivision_restrict_space N (isPolyhedron_space W) hWN
  letI : Finite T.faces := hTfin.to_subtype
  let A := restrict T W.space
  let Q' := restrict A (boundaryComplex 3 T).space
  let R := subcomplexGeneratedBy T A.facesᶜ
  letI : Finite A.faces := (restrict_faces_finite T W.space).to_subtype
  letI : Finite Q'.faces := (restrict_faces_finite A (boundaryComplex 3 T).space).to_subtype
  letI : Finite R.faces := (subcomplexGeneratedBy_faces_finite T A.facesᶜ).to_subtype
  have hAspace : A.space = W.space := hATspace
  have hT : IsCombinatorialManifoldWithBoundary 3 T := hN.of_isSubdivision hTN
  have hAT : A.faces ⊆ T.faces := restrict_faces_subset T W.space
  have hAid : IsPLHomeomorphOn (id : E → E) W.space A.space := by
    rw [hAspace]
    exact (isPolyhedron_space W).isPLHomeomorphOn_id
  have hA : IsCombinatorialManifoldWithBoundary 3 A := hW.of_isPLHomeomorphOn hAid
  have hQ'space : Q'.space = Q.space := by
    change (restrict A (boundaryComplex 3 T).space).space = Q.space
    rw [restrict_space_eq_inter_of_faces_subset T A (boundaryComplex 3 T) hAT
      (boundaryComplex_faces_subset 3 T), hAspace,
      boundaryComplex_space_of_isSubdivision N T hN hTN]
    exact htrace
  have hQid : IsPLHomeomorphOn (id : E → E) Q.space Q'.space := by
    rw [hQ'space]
    exact (isPolyhedron_space Q).isPLHomeomorphOn_id
  have hQ' : IsCombinatorialManifoldWithBoundary 2 Q' := hQ.of_isPLHomeomorphOn hQid
  have hR : IsCombinatorialManifoldWithBoundary 3 R := hT.complement T A hA hAT hQ'
  have hRsp : R.space = closure (N.space \ W.space) := by
    rw [← closure_space_sdiff_space_eq_subcomplexGeneratedBy T T A Subset.rfl hAT,
      hTN.space_eq, hAspace]
  have hRN : R.space ⊆ N.space := by
    rw [hRsp]
    exact closure_minimal sdiff_subset (isPolyhedron_space N).isClosed
  have hcover : W.space ∪ R.space = N.space := by
    apply Subset.antisymm (union_subset hWN hRN)
    intro x hx
    by_cases hxW : x ∈ W.space
    · exact Or.inl hxW
    · exact Or.inr (hRsp.symm.subset (subset_closure ⟨hx, hxW⟩))
  obtain ⟨hseam, hOld⟩ := actual_interfaces N W R Q hN hW hR hQ hWN hRsp htrace
  exact ⟨R, Set.toFinite R.faces, hR, hRsp, hRN, hcover, hseam, hOld,
    boundaryComplex_space_of_closure_sdiff N W R hN hW hWN hR hRsp⟩

end RauzyN4.FiniteManifoldComplement

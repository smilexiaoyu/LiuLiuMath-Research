import RauzyN4.OriginalBoundaryLocalH1Certified

/-! Compact capture in the entire exterior of the original core.

The new shell is obtained by triangulating the literal set `closure (K \ N)`.
Its old boundary is exactly the entire boundary of N.  Consequently a proper
disk in this shell avoids the whole old core, not merely one selected surface.
No connectedness of the shell or boundary-to-core injectivity is assumed.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorNullhomotopyShell

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual complement of a core wholly inside a finite PL three-manifold
is again a finite PL three-manifold.  This is the fixed vertex-link complement
argument, used without importing any duplicate pinned Loop-Theorem modules. -/
theorem exists_manifold_shell
    (K N : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite N.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNK : N.space ⊆ K.space)
    (hdis : Disjoint N.space (boundaryComplex 3 K).space) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 R ∧
      R.space = closure (K.space \ N.space) := by
  obtain ⟨T, hT, hTfin, hTN⟩ := exists_isSubdivision_restrict_isSubdivision K N hNK
  letI : Finite T.faces := hTfin.to_subtype
  let A := restrict T N.space
  letI : Finite A.faces := (restrict_faces_finite T N.space).to_subtype
  have hA : IsCombinatorialManifoldWithBoundary 3 A := hN.of_isSubdivision hTN
  have hAT : A.faces ⊆ T.faces := restrict_faces_subset T N.space
  have hAspace : A.space = N.space := hTN.space_eq
  have hdisT : Disjoint A.space (boundaryComplex 3 T).space := by
    rw [hAspace, boundaryComplex_space_of_isSubdivision K T hK hT]
    exact hdis
  have htrace : IsCombinatorialManifoldWithBoundary 2
      (restrict A (boundaryComplex 3 T).space) := by
    intro v hv
    exact (disjoint_left.mp hdisT
      (A.subset_space hv.1 (Finset.mem_singleton_self v))
      (hv.2 (subset_convexHull ℝ _ (Finset.mem_singleton_self v)))).elim
  refine ⟨subcomplexGeneratedBy T A.facesᶜ, subcomplexGeneratedBy_faces_finite T A.facesᶜ,
    (hK.of_isSubdivision hT).complement T A hA hAT htrace, ?_⟩
  rw [← closure_space_sdiff_space_eq_subcomplexGeneratedBy T T A Subset.rfl hAT,
    hT.space_eq, hAspace]

/-- Capture any compact subset of the literal closed exterior in a finite
shell, while preserving the complete old boundary and its disjointness from
the new outer boundary.  The two complexes and every displayed identity are
outputs of the construction. -/
theorem exists_compact_exterior_shell
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3)
    (U : Set E) (hU : IsOpen U) (hNU : N.space ⊆ U)
    (C : Set E) (hC : IsCompact C) (hCE : C ⊆ U \ interior N.space) :
    ∃ (K R : Geometry.SimplicialComplex ℝ E)
      (_hKfin : K.faces.Finite) (_hRfin : R.faces.Finite),
      IsCombinatorialManifoldWithBoundary 3 K ∧
      IsCombinatorialManifoldWithBoundary 3 R ∧
      N.space ⊆ interior K.space ∧ R.space ⊆ U ∧ C ⊆ R.space ∧
      N.space ∩ R.space = (boundaryComplex 3 N).space ∧
      (boundaryComplex 3 R).space =
        (boundaryComplex 3 K).space ∪ (boundaryComplex 3 N).space ∧
      Disjoint (boundaryComplex 3 K).space (boundaryComplex 3 N).space := by
  have hcompact : IsCompact (N.space ∪ C) := (isPolyhedron_space N).isCompact.union hC
  have hinside : N.space ∪ C ⊆ U := union_subset hNU (hCE.trans sdiff_subset)
  obtain ⟨K, hKfin, hK, hcapture, hKU⟩ :=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim hcompact hU hinside
  letI : Finite K.faces := hKfin.to_subtype
  letI : Finite (boundaryComplex 3 K).faces :=
    (boundaryComplex_faces_finite 3 K).to_subtype
  letI : Finite (boundaryComplex 3 N).faces :=
    (boundaryComplex_faces_finite 3 N).to_subtype
  have hNKint : N.space ⊆ interior K.space := subset_union_left.trans hcapture
  have hNK : N.space ⊆ K.space := hNKint.trans interior_subset
  have hdis : Disjoint N.space (boundaryComplex 3 K).space := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK]
    apply disjoint_left.mpr
    intro x hxN hxfront
    exact hxfront.2 (hNKint hxN)
  obtain ⟨R, hRfin, hR, hRspace⟩ := exists_manifold_shell K N hK hN hNK hdis
  letI : Finite R.faces := hRfin.to_subtype
  have hRK : R.space ⊆ K.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hinter : N.space ∩ R.space = (boundaryComplex 3 N).space := by
    rw [hRspace]
    exact inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary K N hK hN hNK hdis
  have hCR : C ⊆ R.space := by
    intro x hxC
    by_cases hxN : x ∈ N.space
    · have hxfront : x ∈ frontier N.space := ⟨subset_closure hxN, (hCE hxC).2⟩
      have hxbd : x ∈ (boundaryComplex 3 N).space := by
        rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
        exact hxfront
      exact (hinter.symm.subset hxbd).2
    · rw [hRspace]
      exact subset_closure ⟨interior_subset (hcapture (Or.inr hxC)), hxN⟩
  have hdiffK : (boundaryComplex 3 K).space \ N.space =
      (boundaryComplex 3 K).space := by
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, fun hxN => disjoint_left.mp hdis hxN hx⟩
  have hdiffN : (boundaryComplex 3 N).space \ (boundaryComplex 3 K).space =
      (boundaryComplex 3 N).space := by
    ext x
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, disjoint_left.mp hdis (boundaryComplex_space_subset 3 N hx)⟩
  have hboundary : (boundaryComplex 3 R).space =
      (boundaryComplex 3 K).space ∪ (boundaryComplex 3 N).space := by
    rw [boundaryComplex_space_of_closure_sdiff K N R hK hN hNK hR hRspace,
      hdiffK, hdiffN, (isPolyhedron_space (boundaryComplex 3 K)).isClosed.closure_eq,
      (isPolyhedron_space (boundaryComplex 3 N)).isClosed.closure_eq]
  have hbdDis : Disjoint (boundaryComplex 3 K).space (boundaryComplex 3 N).space := by
    apply disjoint_left.mpr
    intro x hxK hxN
    exact disjoint_left.mp hdis (boundaryComplex_space_subset 3 N hxN) hxK
  exact ⟨K, R, hKfin, hRfin, hK, hR, hNKint, hRK.trans hKU, hCR,
    hinter, hboundary, hbdDis⟩

end RauzyN4.ExteriorNullhomotopyShell

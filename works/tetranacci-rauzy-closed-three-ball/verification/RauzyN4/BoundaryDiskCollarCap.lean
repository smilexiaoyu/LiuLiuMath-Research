import RauzyN4.PinnedLoopCompatible

/-!
Given an actual disk in the boundary of an actual three-ball and
an actual boundary annulus collar on its rim, construct the entire
opposite disk.  The complement disk, its boundary, and all three
boundary pieces are proved from the given carriers.  No opposite
disk or boundary-sphere decomposition is assumed.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BoundaryDiskCollarCap

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2

theorem exists_actual_cap
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsPLBall 3 K.space) (hA : IsPLBall 2 A.space)
    (hAS : A.space ⊆ (boundaryComplex 3 K).space)
    {Walls : Set E} (w : E × ℝ → E)
    (hw : IsPLHomeomorphOn w ((boundaryComplex 2 A).space ×ˢ Icc (0 : ℝ) 1) Walls)
    (hw₀ : ∀ x ∈ (boundaryComplex 2 A).space, w (x, 0) = x)
    (hWS : Walls ⊆ (boundaryComplex 3 K).space)
    (hWA : Walls ∩ A.space = (boundaryComplex 2 A).space) :
    ∃ B : Geometry.SimplicialComplex ℝ E,
      B.faces.Finite ∧ IsPLBall 2 B.space ∧
      B.space = closure ((boundaryComplex 3 K).space \ (A.space ∪ Walls)) ∧
      Disjoint A.space B.space ∧
      w '' ((boundaryComplex 2 A).space ×ˢ {(1 : ℝ)}) = (boundaryComplex 2 B).space ∧
      Walls ∩ B.space = (boundaryComplex 2 B).space ∧
      (A.space ∪ B.space) ∪ Walls = (boundaryComplex 3 K).space := by
  classical
  let J := (boundaryComplex 2 A).space
  have hS := isPLSphere_boundaryComplex_space_of_isPLBall K hK
  obtain ⟨r, hr⟩ := hA
  have hAbd : J = r '' Circle := by
    dsimp only [J]
    simpa only [simplexBoundary_stdVertices_space] using
      boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex A hr
  have hw' : IsPLHomeomorphOn w ((r '' Circle) ×ˢ Icc (0 : ℝ) 1) Walls := by
    rwa [← hAbd]
  have hw₀' : ∀ x ∈ r '' Circle, w (x, 0) = x := by
    rwa [← hAbd]
  have hWA' : Walls ∩ A.space = r '' Circle := hWA.trans hAbd
  obtain ⟨q, hq, hqb, hdis⟩ :=
    hr.exists_isPLHomeomorphOn_union_collar zero_lt_one hw' hw₀' hWA'
  have hbigS : A.space ∪ Walls ⊆ (boundaryComplex 3 K).space := union_subset hAS hWS
  have hbig : IsPLBall 2 (A.space ∪ Walls) := ⟨q, hq⟩
  let R := closure ((boundaryComplex 3 K).space \ (A.space ∪ Walls))
  have hR : IsPLBall 2 R := hS.isPLBall_closure_sdiff hbig hbigS
  have hRS : R ⊆ (boundaryComplex 3 K).space :=
    closure_minimal sdiff_subset hS.isPolyhedron.isClosed
  have hmeet : (A.space ∪ Walls) ∩ R = q '' Circle :=
    hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hbigS
  obtain ⟨B, hBfin, hBspace⟩ := hR.isPolyhedron.exists_simplicialComplex
  letI : Finite B.faces := hBfin.to_subtype
  have hB : IsPLBall 2 B.space := hBspace.symm ▸ hR
  obtain ⟨b, hb⟩ := hR
  have hbB : IsPLHomeomorphOn b (stdSimplex ℝ (Fin 3)) B.space := by rwa [hBspace]
  have hBbd : (boundaryComplex 2 B).space = w '' (J ×ˢ {(1 : ℝ)}) := by
    have hbR : b '' Circle = R ∩ (A.space ∪ Walls) :=
      hS.image_stdSimplexBoundary_complement hbig hbigS hb
    have hbtop : b '' Circle = w '' (J ×ˢ {(1 : ℝ)}) := by
      rw [hbR, inter_comm, hmeet, hqb, ← hAbd]
    have hboundary : (boundaryComplex 2 B).space = b '' Circle := by
      simpa only [simplexBoundary_stdVertices_space] using
        boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex B hbB
    exact hboundary.trans hbtop
  have hAB : Disjoint A.space B.space := by
    refine disjoint_left.mpr fun x hxA hxB => ?_
    have hxR : x ∈ R := hBspace.subset hxB
    exact disjoint_left.mp hdis hxA (hmeet.subset ⟨Or.inl hxA, hxR⟩)
  have hWB : Walls ∩ B.space = (boundaryComplex 2 B).space := by
    rw [hBbd]
    apply Subset.antisymm
    · rintro x ⟨hxW, hxB⟩
      rw [hAbd, ← hqb]
      exact hmeet.subset ⟨Or.inr hxW, hBspace.subset hxB⟩
    · rintro x ⟨⟨y, t⟩, ⟨hy, ht⟩, hxy⟩
      have ht1 : t = 1 := ht
      subst t
      have hxW : x ∈ Walls := hxy ▸ hw.bijOn.mapsTo ⟨hy, zero_le_one, le_rfl⟩
      have hxq : x ∈ q '' Circle := by
        rw [hqb, ← hAbd]
        exact ⟨(y, 1), ⟨hy, rfl⟩, hxy⟩
      exact ⟨hxW, hBspace.symm.subset (hmeet.symm.subset hxq).2⟩
  have hcover : (A.space ∪ B.space) ∪ Walls = (boundaryComplex 3 K).space := by
    apply Subset.antisymm
    · exact union_subset (union_subset hAS (hBspace.subset.trans hRS)) hWS
    · intro x hxS
      by_cases hxA : x ∈ A.space
      · exact Or.inl (Or.inl hxA)
      by_cases hxW : x ∈ Walls
      · exact Or.inr hxW
      exact Or.inl (Or.inr (hBspace.symm.subset (subset_closure
        ⟨hxS, fun h => h.elim hxA hxW⟩)))
  exact ⟨B, hBfin, hB, hBspace, hAB, hBbd.symm, hWB, hcover⟩

end RauzyN4.BoundaryDiskCollarCap

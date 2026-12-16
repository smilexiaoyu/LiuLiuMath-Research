import RauzyN4.ExteriorHandleBoundaryGluing

/-! Exact boundary of an actual exterior prism union, once the independent
vertex-link theorem has supplied its manifold structure. All sets below remain
subsets of the original ambient vector space. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorHandleBoundary

set_option autoImplicit false
set_option Elab.async false

private theorem ends_sdiff_side :
    (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)) \
        (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) =
      (stdSimplex ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ ({-1, 1} : Set ℝ) := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨hx, ht⟩, hn⟩
    refine ⟨⟨hx, fun hJ => hn ⟨hJ, ?_⟩⟩, ht⟩
    rcases ht with rfl | rfl <;> norm_num
  · rintro ⟨⟨hx, hn⟩, ht⟩
    exact ⟨⟨hx, ht⟩, fun h => hn h.1⟩

private theorem side_sdiff_ends :
    (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) \
        (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)) =
      stdSimplexBoundary 2 ×ˢ Ioo (-1 : ℝ) 1 := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨⟨hx, ht⟩, hn⟩
    have ht0 : t ≠ -1 := fun h => hn ⟨hx.1, Or.inl h⟩
    have ht1 : t ≠ 1 := fun h => hn ⟨hx.1, Or.inr h⟩
    exact ⟨hx, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  · rintro ⟨hx, ht⟩
    refine ⟨⟨hx, ht.1.le, ht.2.le⟩, ?_⟩
    rintro ⟨-, ht0 | ht1⟩
    · exact ht.1.ne ht0.symm
    · exact ht.2.ne ht1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Delete exactly the open lateral annulus and insert both closed end caps.
This uses the original prism parametrization on [-1,1], without replacing
the actual union or its boundary by an abstract homeomorphic model. -/
theorem boundaryComplex_space_of_exterior_prism
    (N R : Geometry.SimplicialComplex ℝ E) [Finite N.faces] [Finite R.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hdim : Module.finrank ℝ E = 3)
    {B W : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hB : IsPLBall 3 B) (hBN : B ∩ N.space = W)
    (hWN : W ⊆ frontier N.space)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hRspace : R.space = N.space ∪ B) :
    (boundaryComplex 3 R).space =
      ((boundaryComplex 3 N).space \
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (-1 : ℝ) 1)) ∪
        f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)) := by
  classical
  letI : DecidableEq (Fin 3 → ℝ) := Classical.decEq _
  letI : DecidableEq ((Fin 3 → ℝ) × ℝ) := Classical.decEq _
  let P := stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1
  let S := stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1
  let T := stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)
  have hP : IsPLBall 3 P :=
    isPLBall_three_prod (isPLBall_stdSimplex 2) (isPLBall_Icc (by norm_num))
  have hSP : S ⊆ P := fun _ h => ⟨h.1.1, h.2⟩
  have hTP : T ⊆ P := by
    rintro ⟨x, t⟩ ⟨hx, ht | ht⟩
    · exact ⟨hx, by rw [ht]; norm_num⟩
    · exact ⟨hx, by rw [ht]; norm_num⟩
  obtain ⟨D, hDfin, hDspace⟩ := (isPLBall_stdSimplex 2).isPolyhedron.exists_simplicialComplex
  letI : Finite D.faces := hDfin.to_subtype
  have hDball : IsPLBall 2 D.space := hDspace.symm ▸ isPLBall_stdSimplex 2
  have hid := (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  have hDbd : (boundaryComplex 2 D).space = stdSimplexBoundary 2 := by
    simpa only [image_id] using (hid.image_stdSimplexBoundary_eq_boundaryComplex D hDspace).symm
  obtain ⟨Q, hQfin, hQspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  letI : Finite Q.faces := hQfin.to_subtype
  have hQball : IsPLBall 3 Q.space := hQspace.symm ▸ hP
  have hQprism : Q.space = D.space ×ˢ Icc (-1 : ℝ) 1 := by rwa [hDspace]
  have hQbd : (boundaryComplex 3 Q).space = S ∪ T := by
    rw [boundaryComplex_space_prism D hDball (by norm_num : (-1 : ℝ) < 1) Q hQprism,
      hDspace, hDbd, union_comm]
  obtain ⟨L, hLfin, hLspace⟩ := hB.isPolyhedron.exists_simplicialComplex
  letI : Finite L.faces := hLfin.to_subtype
  have hLball : IsPLBall 3 L.space := hLspace.symm ▸ hB
  have hfQL : IsPLHomeomorphOn f Q.space L.space := by rwa [hQspace, hLspace]
  have hLbd : (boundaryComplex 3 L).space = W ∪ f '' T := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn Q L
      hQball.isCombinatorialManifoldWithBoundary hfQL, hQbd, image_union, ← hW]
  have hTclosed : IsClosed T :=
    (isClosed_stdSimplex ℝ (Fin 3)).prod
      (Set.Finite.insert (-1 : ℝ) (finite_singleton 1)).isClosed
  have hFTclosed : IsClosed (f '' T) :=
    ((hP.isPolyhedron.isCompact.of_isClosed_subset hTclosed hTP).image_of_continuousOn
      (hf.isPiecewiseAffineOn.continuousOn.mono hTP)).isClosed
  have himageDiff (A C : Set ((Fin 3 → ℝ) × ℝ)) (hA : A ⊆ P) (hC : C ⊆ P) :
      f '' (A \ C) = f '' A \ f '' C := by
    rw [(hf.bijOn.injOn.mono hA).image_sdiff, hf.bijOn.injOn.image_inter hA hC]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hdense : T ⊆ closure (T \ S) := by
    have hcl : closure (stdSimplex ℝ (Fin 3) \ stdSimplexBoundary 2) =
        stdSimplex ℝ (Fin 3) := by
      simpa only [image_id] using hid.closure_sdiff_image_stdSimplexBoundary
    change stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ) ⊆ _
    rw [show T \ S = (stdSimplex ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ
        ({-1, 1} : Set ℝ) from ends_sdiff_side, closure_prod_eq, hcl,
      (Set.Finite.insert (-1 : ℝ) (finite_singleton 1)).isClosed.closure_eq]
  have hFTdense : f '' T ⊆ closure (f '' T \ W) := by
    rw [hW, ← himageDiff T S hTP hSP,
      ← hf.image_closure hP.isPolyhedron.isCompact (sdiff_subset.trans hTP)]
    exact image_mono hdense
  have hNbd : W ⊆ (boundaryComplex 3 N).space := by
    rwa [frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN] at hWN
  have hout := boundaryComplex_space_of_relative_gluing N L R hN
    hLball.isCombinatorialManifoldWithBoundary hR (by rwa [hLspace])
    (show N.space ∩ L.space = W by rw [hLspace, inter_comm]; exact hBN)
    hNbd hLbd hFTclosed hFTdense
  have hwallopen : W \ f '' T = f '' (stdSimplexBoundary 2 ×ˢ Ioo (-1 : ℝ) 1) := by
    rw [hW, ← himageDiff S T hSP hTP]
    exact congrArg (fun A => f '' A) side_sdiff_ends
  simpa only [hwallopen] using hout

/-- The corresponding equality for the ambient frontier of the literal union. -/
theorem frontier_union_of_exterior_prism
    (N R : Geometry.SimplicialComplex ℝ E) [Finite N.faces] [Finite R.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hdim : Module.finrank ℝ E = 3)
    {B W : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hB : IsPLBall 3 B) (hBN : B ∩ N.space = W)
    (hWN : W ⊆ frontier N.space)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1))
    (hRspace : R.space = N.space ∪ B) :
    frontier (N.space ∪ B) =
      (frontier N.space \ f '' (stdSimplexBoundary 2 ×ˢ Ioo (-1 : ℝ) 1)) ∪
        f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)) := by
  rw [← hRspace, frontier_space_eq_boundaryComplex_space_of_finrank hdim R hR,
    frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
  exact boundaryComplex_space_of_exterior_prism N R hN hR hdim hB hBN hWN hf hW hRspace

end RauzyN4.ExteriorHandleBoundary

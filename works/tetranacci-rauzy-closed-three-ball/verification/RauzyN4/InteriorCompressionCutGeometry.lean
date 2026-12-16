import RauzyN4.InteriorCompressionThickening
import RauzyN4.ExteriorHandleUnionGeometry

/-!
# The literal complement of an interior compression prism

The cut is the actual ambient subset `closure (N.space \ B)`.  Its manifold
structure comes from the fixed ManifoldComplement theorem.  BoundaryComplement
and the actual annular trace then prove that reattaching B meets the cut in
exactly the two explicit end caps.  No complement-manifold or restoration
intersection premise is introduced.
-/

noncomputable section

open Set Topology
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.InteriorCompressionGeometry

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

open Classical in
/-- The fixed upstream simplex-prism frontier argument, restated publicly in
the checkpoint namespace.  Its upstream helper was private. -/
theorem simplexPrism_frontier {B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hdim : Module.finrank ℝ E = 3) :
    frontier B = f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ) ∪
      stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) := by
  letI : DecidableEq (Fin 3 → ℝ) := Classical.decEq _
  obtain ⟨Q, hQfin, hQspace⟩ := (isPLBall_stdSimplex 2).isPolyhedron.exists_simplicialComplex
  letI : Finite Q.faces := hQfin.to_subtype
  have hQ : IsPLBall 2 Q.space := hQspace.symm ▸ isPLBall_stdSimplex 2
  have hi : IsPLHomeomorphOn id (stdSimplex ℝ (Fin 3)) Q.space := by
    rw [hQspace]
    exact (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  have hQbd : (boundaryComplex 2 Q).space = stdSimplexBoundary 2 := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex Q hi,
      simplexBoundary_stdVertices_space, image_id]
  have hf' : IsPLHomeomorphOn f (Q.space ×ˢ Icc (-1 : ℝ) 1) B := by rwa [hQspace]
  rw [hf'.frontier_prism_image Q hQ (by norm_num : (-1 : ℝ) < 1) hdim, hQspace, hQbd]

/-- The explicit end slices are genuine PL disks, with the original f. -/
theorem simplexPrism_slice {B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    IsPLHomeomorphOn (fun x => f (x, t)) (stdSimplex ℝ (Fin 3))
      (f '' (stdSimplex ℝ (Fin 3) ×ˢ {t})) := by
  have hconst := (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const t
  exact hconst.trans (hf.restrict
    ((isPLBall_stdSimplex 2).of_isPLHomeomorphOn hconst).isPolyhedron
    (fun z hz => ⟨hz.1, hz.2.symm ▸ ht⟩))

/-- The two actual end caps are disjoint. -/
theorem simplexPrism_caps_disjoint {B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B) :
    Disjoint (f '' (stdSimplex ℝ (Fin 3) ×ˢ {(-1 : ℝ)}))
      (f '' (stdSimplex ℝ (Fin 3) ×ˢ {(1 : ℝ)})) := by
  apply disjoint_left.mpr
  rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
  have hxP : x ∈ stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 := by
    exact ⟨hx.1, by rw [hx.2]; norm_num⟩
  have hzP : z ∈ stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 := by
    exact ⟨hz.1, by rw [hz.2]; norm_num⟩
  have heq := congrArg Prod.snd (hf.bijOn.injOn hxP hzP (hxy.trans hzy.symm))
  rw [hx.2, hz.2] at heq
  norm_num at heq

private theorem model_caps_sdiff_side :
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

/-- Removing the common boundary circles from the closed caps leaves a dense
subset of those same actual caps. -/
theorem simplexPrism_caps_closure_sdiff_wall {B W : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)) :
    closure (f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)) \ W) =
      f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)) := by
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
  have hTclosed : IsClosed T :=
    (isClosed_stdSimplex ℝ (Fin 3)).prod
      (Set.Finite.insert (-1 : ℝ) (finite_singleton 1)).isClosed
  have hFTclosed : IsClosed (f '' T) :=
    ((hP.isPolyhedron.isCompact.of_isClosed_subset hTclosed hTP).image_of_continuousOn
      (hf.isPiecewiseAffineOn.continuousOn.mono hTP)).isClosed
  have himageDiff : f '' (T \ S) = f '' T \ f '' S := by
    rw [(hf.bijOn.injOn.mono hTP).image_sdiff, hf.bijOn.injOn.image_inter hTP hSP]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hdense : T ⊆ closure (T \ S) := by
    have hid := (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
    have hcl : closure (stdSimplex ℝ (Fin 3) \ stdSimplexBoundary 2) =
        stdSimplex ℝ (Fin 3) := by
      simpa only [image_id] using hid.closure_sdiff_image_stdSimplexBoundary
    change stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ) ⊆ _
    rw [show T \ S = (stdSimplex ℝ (Fin 3) \ stdSimplexBoundary 2) ×ˢ
      ({-1, 1} : Set ℝ) from model_caps_sdiff_side, closure_prod_eq, hcl,
      (Set.Finite.insert (-1 : ℝ) (finite_singleton 1)).isClosed.closure_eq]
  apply Subset.antisymm (closure_minimal sdiff_subset hFTclosed)
  rw [hW, ← himageDiff, ← hf.image_closure hP.isPolyhedron.isCompact
    (sdiff_subset.trans hTP)]
  exact image_mono hdense

open Classical in
/-- The fixed complement theorem applies to the actual annular boundary trace
after a common subdivision.  No manifold premise on the complement is used. -/
theorem exists_manifold_closure_sdiff_of_prism_trace
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3)
    {B W : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hB : IsPLBall 3 B) (hBN : B ⊆ N.space)
    (htrace : B ∩ frontier N.space = W)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 R ∧ R.space = closure (N.space \ B) := by
  classical
  obtain ⟨T, hTN, hTfin, hTB⟩ := exists_isSubdivision_restrict_space N hB.isPolyhedron hBN
  letI : Finite T.faces := hTfin.to_subtype
  let A := restrict T B
  letI : Finite A.faces := (restrict_faces_finite T B).to_subtype
  have hAspace : A.space = B := hTB
  have hA : IsPLBall 3 A.space := hAspace.symm ▸ hB
  let J := restrict A (boundaryComplex 3 T).space
  letI : Finite J.faces := (restrict_faces_finite A (boundaryComplex 3 T).space).to_subtype
  have hJspace : J.space = W := by
    rw [show J.space = (restrict A (boundaryComplex 3 T).space).space from rfl,
      restrict_space_eq_inter_of_faces_subset T A (boundaryComplex 3 T)
        (restrict_faces_subset T B) (boundaryComplex_faces_subset 3 T),
      hAspace, boundaryComplex_space_of_isSubdivision N T hN hTN,
      ← frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
    exact htrace
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  have hfW : IsPLHomeomorphOn f (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) W := by
    rw [hW]
    exact hf.restrict
      (hcircle.isPolyhedron.prod (isPLBall_Icc (by norm_num : (-1 : ℝ) < 1)).isPolyhedron)
      (prod_mono (fun _ hx => hx.1) Subset.rfl)
  have hJ : IsCombinatorialManifoldWithBoundary 2 J :=
    ExteriorHandleUnionGeometry.isCombinatorialManifoldWithBoundary_two_of_pl_circle_prism
      hcircle (by norm_num) hfW J hJspace
  refine ⟨subcomplexGeneratedBy T A.facesᶜ, subcomplexGeneratedBy_faces_finite T A.facesᶜ,
    (hN.of_isSubdivision hTN).complement T A hA.isCombinatorialManifoldWithBoundary
      (restrict_faces_subset T B) hJ, ?_⟩
  rw [← closure_space_sdiff_space_eq_subcomplexGeneratedBy T T A Subset.rfl
    (restrict_faces_subset T B), hTN.space_eq, hAspace]

open Classical in
/-- The actual cut has a finite PL3 triangulation, restores the original core
by union with the same ball, and meets that ball in exactly its two explicit
end caps.  Its precise boundary is also identified. -/
theorem exists_actual_interior_prism_cut
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (hdim : Module.finrank ℝ E = 3)
    {B W : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hB : IsPLBall 3 B) (hBN : B ⊆ N.space)
    (htrace : B ∩ frontier N.space = W)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hW : W = f '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 R ∧
      R.space = closure (N.space \ B) ∧ R.space ⊆ N.space ∧
      R.space ∪ B = N.space ∧
      R.space ∩ B = f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)) ∧
      frontier R.space = closure (frontier N.space \ W) ∪
        f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)) := by
  classical
  obtain ⟨R, hRfin, hR, hRspace⟩ :=
    exists_manifold_closure_sdiff_of_prism_trace N hN hdim hB hBN htrace hf hW
  letI : Finite R.faces := hRfin.to_subtype
  let Caps := f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ))
  have hBfront : frontier B = W ∪ Caps := by
    rw [simplexPrism_frontier hf hdim, image_union, ← hW, union_comm]
  have hCapsB : Caps ⊆ B := by
    rintro x ⟨y, hy, rfl⟩
    apply hf.bijOn.mapsTo
    refine ⟨hy.1, ?_⟩
    rcases hy.2 with ht | ht <;> rw [ht] <;> norm_num
  have hdiffN : frontier N.space \ B = frontier N.space \ W := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      exact ⟨hx, fun hw => hn (htrace.symm.subset hw).1⟩
    · rintro ⟨hx, hn⟩
      exact ⟨hx, fun hb => hn (htrace.subset ⟨hb, hx⟩)⟩
  have hdiffB : frontier B \ frontier N.space = Caps \ W := by
    have hdiff : frontier B \ frontier N.space = frontier B \ W := by
      ext x
      constructor
      · rintro ⟨hx, hn⟩
        exact ⟨hx, fun hw => hn (htrace.symm.subset hw).2⟩
      · rintro ⟨hx, hn⟩
        exact ⟨hx, fun hn' => hn (htrace.subset
          ⟨hB.isPolyhedron.isClosed.frontier_subset hx, hn'⟩)⟩
    rw [hdiff, hBfront, union_sdiff_distrib, sdiff_self, empty_union]
  have hCapsClosure : closure (Caps \ W) = Caps :=
    simplexPrism_caps_closure_sdiff_wall hf hW
  obtain ⟨A, hAfin, hAspace⟩ := hB.isPolyhedron.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  have hAball : IsPLBall 3 A.space := hAspace.symm ▸ hB
  have hA : IsCombinatorialManifoldWithBoundary 3 A := hAball.isCombinatorialManifoldWithBoundary
  have hAN : A.space ⊆ N.space := hAspace.subset.trans hBN
  have hRspaceA : R.space = closure (N.space \ A.space) := by
    simpa only [hAspace] using hRspace
  have hboundary : frontier R.space = closure (frontier N.space \ W) ∪ Caps := by
    have h := boundaryComplex_space_of_closure_sdiff N A R hN hA hAN hR hRspaceA
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim R hR,
      ← frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN,
      ← frontier_space_eq_boundaryComplex_space_of_finrank hdim A hA,
      hAspace, hdiffN, hdiffB, hCapsClosure] at h
    exact h
  have hBRbd : B ∩ R.space ⊆ frontier R.space := by
    have h := inter_space_complement_subset_boundaryComplex N A R hN hA hAN hR hRspaceA
    rw [hAspace, ← frontier_space_eq_boundaryComplex_space_of_finrank hdim R hR] at h
    exact h
  let S := boundaryComplex 3 N
  letI : Finite S.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  have hS : IsCombinatorialManifold 2 S := isCombinatorialManifold_boundaryComplex N hN
  have hSspace : S.space = frontier N.space :=
    (frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN).symm
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  have hfW : IsPLHomeomorphOn f (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) W := by
    rw [hW]
    exact hf.restrict
      (hcircle.isPolyhedron.prod (isPLBall_Icc (by norm_num : (-1 : ℝ) < 1)).isPolyhedron)
      (prod_mono (fun _ hx => hx.1) Subset.rfl)
  have hWS : W ⊆ S.space := by
    rw [hSspace]
    exact fun _ hx => (htrace.symm.subset hx).2
  obtain ⟨A₀, Q, _, _, _, _, hA₀space, hQspace, _, _, hmeet, _⟩ :=
    hS.exists_annulus_complement S hcircle (by norm_num : (-1 : ℝ) < 1) hfW hWS
  have hrim : W ∩ closure (frontier N.space \ W) =
      f '' (stdSimplexBoundary 2 ×ˢ ({-1, 1} : Set ℝ)) := by
    rw [hA₀space, hQspace, hSspace] at hmeet
    exact hmeet
  have hinter : R.space ∩ B = Caps := by
    apply Subset.antisymm
    · rintro x ⟨hxR, hxB⟩
      have hxfront := hBRbd ⟨hxB, hxR⟩
      rw [hboundary] at hxfront
      rcases hxfront with hxold | hxcap
      · have hxNfront : x ∈ frontier N.space :=
          closure_minimal sdiff_subset isClosed_frontier hxold
        have hxW : x ∈ W := htrace.subset ⟨hxB, hxNfront⟩
        exact image_mono (prod_mono (fun _ hx => hx.1) Subset.rfl)
          (hrim.subset ⟨hxW, hxold⟩)
      · exact hxcap
    · intro x hxcap
      exact ⟨(isPolyhedron_space R).isClosed.frontier_subset
        (hboundary.symm.subset (Or.inr hxcap)), hCapsB hxcap⟩
  have hRN : R.space ⊆ N.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space N).isClosed
  have hunion : R.space ∪ B = N.space := by
    apply Subset.antisymm (union_subset hRN hBN)
    intro x hxN
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · exact Or.inl (hRspace.symm.subset (subset_closure ⟨hxN, hxB⟩))
  exact ⟨R, hRfin, hR, hRspace, hRN, hunion, hinter, hboundary⟩

end RauzyN4.InteriorCompressionGeometry

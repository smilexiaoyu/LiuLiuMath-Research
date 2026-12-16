import RauzyN4.FiniteSurfaceComplement

/-!
Cut the same finite surface along a specified actual interior curve
product.  The complementary finite surface and both new boundary
levels are constructed internally.  Every old boundary point is
retained literally.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualCurveProductCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private theorem boundaryComplex_eq_canonical
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (d : DecidableEq G) (n : ℕ) (K : Geometry.SimplicialComplex ℝ G) :
    @boundaryComplex G _ _ d n K = @boundaryComplex G _ _ (Classical.decEq G) n K := by
  exact congrArg (fun d' : DecidableEq G => @boundaryComplex G _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq G))

structure Data (N : Geometry.SimplicialComplex ℝ E)
    (A : Geometry.SimplicialComplex ℝ F) (f : F × ℝ → E) (a b : ℝ) where
  neighborhood : Geometry.SimplicialComplex ℝ E
  remainder : Geometry.SimplicialComplex ℝ E
  finite_neighborhood : neighborhood.faces.Finite
  finite_remainder : remainder.faces.Finite
  neighborhood_space : neighborhood.space = f '' (A.space ×ˢ Icc a b)
  neighborhood_manifold : IsCombinatorialManifoldWithBoundary 2 neighborhood
  remainder_manifold : IsCombinatorialManifoldWithBoundary 2 remainder
  product_map : IsPLHomeomorphOn f (A.space ×ˢ Icc a b) neighborhood.space
  neighborhood_subset : neighborhood.space ⊆ N.space
  remainder_space : remainder.space = closure (N.space \ neighborhood.space)
  remainder_subset : remainder.space ⊆ N.space
  union_eq : neighborhood.space ∪ remainder.space = N.space
  neighborhood_boundary : (boundaryComplex 2 neighborhood).space =
    f '' (A.space ×ˢ {a, b})
  seam_eq : neighborhood.space ∩ remainder.space = f '' (A.space ×ˢ {a, b})
  old_boundary_retained : (boundaryComplex 2 N).space ⊆ remainder.space
  remainder_boundary : (boundaryComplex 2 remainder).space =
    (boundaryComplex 2 N).space ∪ f '' (A.space ×ˢ {a, b})

/-- No complementary complex or new boundary parametrization is an
input: they are constructed from the original actual product. -/
theorem exists_actual_middle_cut
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 2 N)
    (A : Geometry.SimplicialComplex ℝ F) [Finite A.faces]
    (hA : IsCombinatorialManifold 1 A)
    {f : F × ℝ → E} {W : Set E}
    (hf : IsPLHomeomorphOn f (A.space ×ˢ Icc (0 : ℝ) 1) W)
    (hWN : W ⊆ N.space) (hWB : Disjoint W (boundaryComplex 2 N).space)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    Nonempty (Data N A f a b) := by
  letI : Finite (boundaryComplex 2 N).faces := (boundaryComplex_faces_finite 2 N).to_subtype
  have hAbd : (boundaryComplex 1 A).space = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨s, hs, _⟩ := (boundaryComplex 1 A).mem_space_iff.mp hx
    have hfaces : (boundaryComplex 1 A).faces = ∅ := by
      simpa only [boundaryComplex_eq_canonical] using hA.boundaryComplex_faces_eq_empty A
    rw [hfaces] at hs
    exact hs
  have hP : IsPolyhedron (A.space ×ˢ Icc a b) :=
    (isPolyhedron_space A).prod isHPolytope_Icc.isPolyhedron
  have hsub : A.space ×ˢ Icc a b ⊆ A.space ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono subset_rfl (fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)
  have hfP := hf.restrict hP hsub
  obtain ⟨T, hTfin, hTspace⟩ := hP.exists_simplicialComplex
  letI : Finite T.faces := hTfin.to_subtype
  have hT := hA.isCombinatorialManifoldWithBoundary.prod_Icc_one A hab T hTspace
  have hTbd : (boundaryComplex 2 T).space = A.space ×ˢ {a, b} := by
    have hprod := boundaryComplex_space_prod_Icc_one A hA.isCombinatorialManifoldWithBoundary
      hab T hTspace
    simp only [boundaryComplex_eq_canonical] at hprod hAbd ⊢
    rw [hprod, hAbd, empty_prod, union_empty]
  obtain ⟨B, hBfin, hBspace⟩ := (hfP.isPiecewiseAffineOn.isPolyhedron_image hP).exists_simplicialComplex
  letI : Finite B.faces := hBfin.to_subtype
  letI : Finite (boundaryComplex 2 B).faces := (boundaryComplex_faces_finite 2 B).to_subtype
  have hfB : IsPLHomeomorphOn f T.space B.space := by
    rw [hTspace, hBspace]
    exact hfP
  have hB := hT.of_isPLHomeomorphOn hfB
  have hBW : B.space ⊆ W := by
    rw [hBspace]
    rintro x ⟨p, hp, rfl⟩
    exact hf.bijOn.mapsTo (hsub hp)
  have hBN := hBW.trans hWN
  have hBdisj : Disjoint B.space (boundaryComplex 2 N).space := hWB.mono_left hBW
  have hBbdDisj : Disjoint (boundaryComplex 2 B).space (boundaryComplex 2 N).space :=
    hBdisj.mono_left (boundaryComplex_space_subset 2 B)
  have hBbd : (boundaryComplex 2 B).space = f '' (A.space ×ˢ {a, b}) := by
    have h := boundaryComplex_space_of_isPLHomeomorphOn T B hT hfB
    simp only [boundaryComplex_eq_canonical] at h hTbd ⊢
    rw [h, hTbd]
  obtain ⟨Q, hQfin, hQspace⟩ := (IsPolyhedron.empty : IsPolyhedron (∅ : Set E)).exists_simplicialComplex
  letI : Finite Q.faces := hQfin.to_subtype
  have hQ : IsCombinatorialManifoldWithBoundary 1 Q := by
    apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods Q
    intro x hx
    rw [hQspace] at hx
    exact False.elim hx
  have htrace : B.space ∩ (boundaryComplex 2 N).space = Q.space := by
    rw [hQspace]
    exact Set.disjoint_iff_inter_eq_empty.mp hBdisj
  obtain ⟨R, hRfin, hR, hRsp, hRN, hcover, hseam, hOld, hRbd⟩ :=
    FiniteSurfaceComplement.exists_actual_complement N B Q hN hB hQ hBN htrace
  have hseam' : B.space ∩ R.space = f '' (A.space ×ˢ {a, b}) := by
    rw [sdiff_eq_left.mpr hBbdDisj,
      (isPolyhedron_space (boundaryComplex 2 B)).isClosed.closure_eq, hBbd] at hseam
    exact hseam
  have hOld' : (boundaryComplex 2 N).space ⊆ R.space := by
    rw [hQspace, sdiff_empty,
      (isPolyhedron_space (boundaryComplex 2 N)).isClosed.closure_eq] at hOld
    exact fun _ hx => (hOld.symm.subset hx).1
  have hRbd' : (boundaryComplex 2 R).space =
      (boundaryComplex 2 N).space ∪ f '' (A.space ×ˢ {a, b}) := by
    rw [sdiff_eq_left.mpr hBdisj.symm, sdiff_eq_left.mpr hBbdDisj,
      (isPolyhedron_space (boundaryComplex 2 N)).isClosed.closure_eq,
      (isPolyhedron_space (boundaryComplex 2 B)).isClosed.closure_eq, hBbd] at hRbd
    exact hRbd
  exact ⟨{
    neighborhood := B
    remainder := R
    finite_neighborhood := hBfin
    finite_remainder := hRfin
    neighborhood_space := hBspace
    neighborhood_manifold := hB
    remainder_manifold := hR
    product_map := by rw [hBspace]; exact hfP
    neighborhood_subset := hBN
    remainder_space := hRsp
    remainder_subset := hRN
    union_eq := hcover
    neighborhood_boundary := hBbd
    seam_eq := hseam'
    old_boundary_retained := hOld'
    remainder_boundary := hRbd'
  }⟩

end RauzyN4.ActualCurveProductCut

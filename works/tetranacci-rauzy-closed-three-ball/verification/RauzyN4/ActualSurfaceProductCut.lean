import RauzyN4.SurfacePrismGeometry
import RauzyN4.FiniteManifoldComplement

/-!
Finite cutting inside the same actual surface-product neighborhood.
The retained product map is restricted to the specified middle band;
its original-boundary trace and literal complementary finite complex
are constructed internally.  The surface may have boundary, so this
applies to a proper annulus as well as to a disk.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualSurfaceProductCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private theorem boundaryComplex_eq_canonical
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (d : DecidableEq G) (n : ℕ) (K : Geometry.SimplicialComplex ℝ G) :
    @boundaryComplex G _ _ d n K = @boundaryComplex G _ _ (Classical.decEq G) n K :=
  congrArg (fun d' : DecidableEq G => @boundaryComplex G _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq G))

structure Data (N : Geometry.SimplicialComplex ℝ E)
    (A : Geometry.SimplicialComplex ℝ F) (f : F × ℝ → E) (a b : ℝ) where
  neighborhood : Geometry.SimplicialComplex ℝ E
  boundaryTrace : Geometry.SimplicialComplex ℝ E
  remainder : Geometry.SimplicialComplex ℝ E
  finite_neighborhood : neighborhood.faces.Finite
  finite_boundaryTrace : boundaryTrace.faces.Finite
  finite_remainder : remainder.faces.Finite
  neighborhood_space : neighborhood.space = f '' (A.space ×ˢ Icc a b)
  trace_space : boundaryTrace.space = f '' ((boundaryComplex 2 A).space ×ˢ Icc a b)
  neighborhood_manifold : IsCombinatorialManifoldWithBoundary 3 neighborhood
  trace_manifold : IsCombinatorialManifoldWithBoundary 2 boundaryTrace
  remainder_manifold : IsCombinatorialManifoldWithBoundary 3 remainder
  product_map : IsPLHomeomorphOn f (A.space ×ˢ Icc a b) neighborhood.space
  neighborhood_subset : neighborhood.space ⊆ N.space
  remainder_space : remainder.space = closure (N.space \ neighborhood.space)
  remainder_subset : remainder.space ⊆ N.space
  union_eq : neighborhood.space ∪ remainder.space = N.space
  trace_eq : neighborhood.space ∩ (boundaryComplex 3 N).space = boundaryTrace.space
  neighborhood_boundary : (boundaryComplex 3 neighborhood).space =
    f '' (A.space ×ˢ {a, b} ∪ (boundaryComplex 2 A).space ×ˢ Icc a b)
  seam_eq : neighborhood.space ∩ remainder.space =
    closure ((boundaryComplex 3 neighborhood).space \ (boundaryComplex 3 N).space)
  old_boundary_cut : remainder.space ∩ (boundaryComplex 3 N).space =
    closure ((boundaryComplex 3 N).space \ boundaryTrace.space)
  remainder_boundary : (boundaryComplex 3 remainder).space =
    closure ((boundaryComplex 3 N).space \ neighborhood.space) ∪
      closure ((boundaryComplex 3 neighborhood).space \ (boundaryComplex 3 N).space)

theorem exists_actual_middle_cut
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (A : Geometry.SimplicialComplex ℝ F) [Finite A.faces]
    (hA : IsCombinatorialManifoldWithBoundary 2 A)
    {f : F × ℝ → E} {W : Set E}
    (hf : IsPLHomeomorphOn f (A.space ×ˢ Icc (0 : ℝ) 1) W)
    (hWN : W ⊆ N.space)
    (hproper : ∀ p ∈ A.space ×ˢ Icc (0 : ℝ) 1,
      f p ∈ (boundaryComplex 3 N).space ↔ p.1 ∈ (boundaryComplex 2 A).space)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    Nonempty (Data N A f a b) := by
  let L := boundaryComplex 2 A
  letI : Finite L.faces := (boundaryComplex_faces_finite 2 A).to_subtype
  have hL : IsCombinatorialManifold 1 L := isCombinatorialManifold_boundaryComplex A hA
  have hS : IsPolyhedron (A.space ×ˢ Icc a b) :=
    (isPolyhedron_space A).prod isHPolytope_Icc.isPolyhedron
  have hT : IsPolyhedron (L.space ×ˢ Icc a b) :=
    (isPolyhedron_space L).prod isHPolytope_Icc.isPolyhedron
  have hsub : A.space ×ˢ Icc a b ⊆ A.space ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono subset_rfl (fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)
  have hLsub : L.space ×ˢ Icc a b ⊆ A.space ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (boundaryComplex_space_subset 2 A)
      (fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)
  have hfS := hf.restrict hS hsub
  have hfT := hf.restrict hT hLsub
  obtain ⟨M, hMfin, hMspace⟩ := hS.exists_simplicialComplex
  obtain ⟨T, hTfin, hTspace⟩ := hT.exists_simplicialComplex
  letI : Finite M.faces := hMfin.to_subtype
  letI : Finite T.faces := hTfin.to_subtype
  have hM := SurfacePrismGeometry.isCombinatorialManifoldWithBoundary_surface_prism hA hab M hMspace
  have hTm := hL.isCombinatorialManifoldWithBoundary.prod_Icc_one L hab T hTspace
  obtain ⟨B, hBfin, hBspace⟩ := (hfS.isPiecewiseAffineOn.isPolyhedron_image hS).exists_simplicialComplex
  obtain ⟨Q, hQfin, hQspace⟩ := (hfT.isPiecewiseAffineOn.isPolyhedron_image hT).exists_simplicialComplex
  letI : Finite B.faces := hBfin.to_subtype
  letI : Finite Q.faces := hQfin.to_subtype
  have hfB : IsPLHomeomorphOn f M.space B.space := by
    rw [hMspace, hBspace]
    exact hfS
  have hfQ : IsPLHomeomorphOn f T.space Q.space := by
    rw [hTspace, hQspace]
    exact hfT
  have hB := hM.of_isPLHomeomorphOn hfB
  have hQ := hTm.of_isPLHomeomorphOn hfQ
  have hBN : B.space ⊆ N.space := by
    rw [hBspace]
    rintro x ⟨p, hp, rfl⟩
    exact hWN (hf.bijOn.mapsTo (hsub hp))
  have htrace : B.space ∩ (boundaryComplex 3 N).space = Q.space := by
    rw [hBspace, hQspace]
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hbd⟩
      exact ⟨p, ⟨(hproper p (hsub hp)).mp hbd, hp.2⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hpS : p ∈ A.space ×ˢ Icc a b :=
        ⟨boundaryComplex_space_subset 2 A hp.1, hp.2⟩
      exact ⟨⟨p, hpS, rfl⟩, (hproper p (hsub hpS)).mpr hp.1⟩
  have hBbd : (boundaryComplex 3 B).space =
      f '' (A.space ×ˢ {a, b} ∪ (boundaryComplex 2 A).space ×ˢ Icc a b) := by
    have hm : (boundaryComplex 3 M).space =
        A.space ×ˢ {a, b} ∪ (boundaryComplex 2 A).space ×ˢ Icc a b := by
      simpa only [boundaryComplex_eq_canonical] using
        SurfacePrismGeometry.boundaryComplex_space_surface_prism hA hab M hMspace
    have hh : (boundaryComplex 3 B).space = f '' (boundaryComplex 3 M).space := by
      simpa only [boundaryComplex_eq_canonical] using
        boundaryComplex_space_of_isPLHomeomorphOn M B hM hfB
    exact hh.trans (congrArg (fun U : Set (F × ℝ) => f '' U) hm)
  obtain ⟨R, hRfin, hR, hRsp, hRN, hcover, hseam, hOld, hRbd⟩ :=
    FiniteManifoldComplement.exists_actual_complement N B Q hN hB hQ hBN htrace
  exact ⟨{
    neighborhood := B
    boundaryTrace := Q
    remainder := R
    finite_neighborhood := hBfin
    finite_boundaryTrace := hQfin
    finite_remainder := hRfin
    neighborhood_space := hBspace
    trace_space := hQspace
    neighborhood_manifold := hB
    trace_manifold := hQ
    remainder_manifold := hR
    product_map := by rw [hBspace]; exact hfS
    neighborhood_subset := hBN
    remainder_space := hRsp
    remainder_subset := hRN
    union_eq := hcover
    trace_eq := htrace
    neighborhood_boundary := hBbd
    seam_eq := hseam
    old_boundary_cut := hOld
    remainder_boundary := hRbd
  }⟩

end RauzyN4.ActualSurfaceProductCut

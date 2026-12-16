import RauzyN4.PartialDoubleBoundaryDisk

/-! The actual seam is proper and the actual fold reflects homotopy. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualPartialDouble

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {K B : Geometry.SimplicialComplex ℝ E}

local instance : DecidableEq E := Classical.decEq _
local instance : DecidableEq (E × E × ℝ) := Classical.decEq _

theorem Data.seam_pl (D : Data K B) [Finite B.faces] :
    IsPLHomeomorphOn D.first B.space D.seam.space := by
  rw [D.seam_first]
  exact D.first_pl.restrict (isPolyhedron_space B) D.seam_source_subset

theorem Data.seam_proper (D : Data K B) [Finite K.faces] [Finite B.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hB : IsCombinatorialManifoldWithBoundary 2 B)
    (hBK : B.faces ⊆ (boundaryComplex 3 K).faces) :
    D.seam.space ∩ (boundaryComplex 3 D.complex).space =
      (boundaryComplex 2 D.seam).space := by
  letI : Finite D.seam.faces := D.seam_finite.to_subtype
  letI : Finite (boundaryComplex 3 K).faces :=
    (boundaryComplex_faces_finite 3 K).to_subtype
  let C := closure ((boundaryComplex 3 K).space \ B.space)
  have hCK : C ⊆ K.space :=
    closure_minimal (sdiff_subset.trans (boundaryComplex_space_subset 3 K))
      (isPolyhedron_space K).isClosed
  have hBC : B.space ∩ C = (boundaryComplex 2 B).space :=
    inter_closure_sdiff_space_eq_boundaryComplex_of_isCombinatorialManifold
      (boundaryComplex 3 K) B (isCombinatorialManifold_boundaryComplex K hK) hB hBK
  have hSB : (boundaryComplex 2 D.seam).space = D.first '' (boundaryComplex 2 B).space :=
    boundaryComplex_space_of_isPLHomeomorphOn B D.seam hB D.seam_pl
  rw [hSB]
  apply Subset.antisymm
  · rintro z ⟨hzS, hzD⟩
    obtain ⟨x, hxB, hzx⟩ := D.seam_first.subset hzS
    have hxK := D.seam_source_subset hxB
    have hxC : x ∈ C := by
      have hzBoth := D.boundary_eq.subset hzD
      rcases hzBoth with hzP | hzQ
      · obtain ⟨y, hyC, hyz⟩ := hzP
        have hyx : y = x := D.first_pl.bijOn.injOn (hCK hyC) hxK (hyz.trans hzx.symm)
        exact hyx ▸ hyC
      · obtain ⟨y, hyC, hyz⟩ := hzQ
        have hxy := (D.cross_eq_iff hxK (hCK hyC)).mp (hzx.trans hyz.symm)
        exact hxy.1.symm ▸ hyC
    exact ⟨x, hBC.subset ⟨hxB, hxC⟩, hzx⟩
  · rintro z ⟨x, hx, rfl⟩
    have hxBC := hBC.symm.subset hx
    refine ⟨D.seam_first.symm.subset ⟨x, hxBC.1, rfl⟩, ?_⟩
    exact D.boundary_eq.symm.subset (Or.inl ⟨x, hxBC.2, rfl⟩)

theorem Data.fold_comp_firstMap (D : Data K B) :
    D.fold.comp D.firstMap = ContinuousMap.id K.space := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact D.fold_first x x.property

theorem Data.fold_comp_secondMap (D : Data K B) :
    D.fold.comp D.secondMap = ContinuousMap.id K.space := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact D.fold_second x x.property

/-- Homotopy in the double of two paths in the first copy already
implies their homotopy in the original manifold. -/
theorem Data.reflects_path_homotopy (D : Data K B) {a b : K.space}
    {p q : Path a b}
    (h : (p.map D.firstMap.continuous).Homotopic (q.map D.firstMap.continuous)) :
    p.Homotopic q := by
  have ha : a = D.fold (D.firstMap a) :=
    (Subtype.ext (D.fold_first a a.property)).symm
  have hb : b = D.fold (D.firstMap b) :=
    (Subtype.ext (D.fold_first b b.property)).symm
  have hfold := (h.map D.fold).pathCast ha hb
  have hp : ((p.map D.firstMap.continuous).map D.fold.continuous).cast ha hb = p := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact D.fold_first (p t) (p t).property
  have hq : ((q.map D.firstMap.continuous).map D.fold.continuous).cast ha hb = q := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact D.fold_first (q t) (q t).property
  rw [hp, hq] at hfold
  exact hfold

end RauzyN4.ActualPartialDouble

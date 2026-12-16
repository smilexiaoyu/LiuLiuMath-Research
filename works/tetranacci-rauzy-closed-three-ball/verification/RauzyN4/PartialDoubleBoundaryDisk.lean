import RauzyN4.ActualPartialDouble
import RauzyN4.TwoArcNullBoundaryDisk

/-!
Relative endpoint homotopy into a boundary subsurface produces an actual
proper disk in its actual partial double.  The chosen boundary arc is
simple; the path in the subsurface need only be continuous.  Thus this
construction does not replace an arbitrary surface path class by a
simple representative.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.TwoArcNullBoundaryDisk

namespace RauzyN4.ActualPartialDouble

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {K B : Geometry.SimplicialComplex ℝ E}

local instance : DecidableEq E := Classical.decEq _
local instance : DecidableEq (E × E × ℝ) := Classical.decEq _

def Data.firstMap (D : Data K B) : C(K.space, D.complex.space) :=
  ⟨fun x => ⟨D.first x, D.union_eq.symm.subset (Or.inl (D.first_pl.bijOn.mapsTo x.property))⟩,
    (continuous_subtype_val.comp D.first_pl.homeomorph.continuous).subtype_mk _⟩

def Data.secondMap (D : Data K B) : C(K.space, D.complex.space) :=
  ⟨fun x => ⟨D.second x, D.union_eq.symm.subset (Or.inr (D.second_pl.bijOn.mapsTo x.property))⟩,
    (continuous_subtype_val.comp D.second_pl.homeomorph.continuous).subtype_mk _⟩

theorem Data.copy_images_inter (D : Data K B) {A : Set E} (hA : A ⊆ K.space) :
    D.first '' A ∩ D.second '' A = D.first '' (A ∩ B.space) := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    have hb := (D.cross_eq_iff (hA hx) (hA hy)).mp hyx.symm
    exact ⟨x, ⟨hx, hb.2⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, (D.agree hxB).symm⟩⟩

private theorem arc_subset_remaining_boundary
    [Finite K.faces] [Finite B.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hB : IsCombinatorialManifoldWithBoundary 2 B)
    (hBK : B.faces ⊆ (boundaryComplex 3 K).faces)
    {A : Set E} {a b : E}
    (hA : A ⊆ (boundaryComplex 3 K).space)
    (hAB : A ∩ B.space = {a, b})
    (ha : a ∈ (boundaryComplex 2 B).space)
    (hb : b ∈ (boundaryComplex 2 B).space) :
    A ⊆ closure ((boundaryComplex 3 K).space \ B.space) := by
  letI : Finite (boundaryComplex 3 K).faces :=
    (boundaryComplex_faces_finite 3 K).to_subtype
  have hBd := boundaryComplex_space_subset_closure_sdiff_of_isCombinatorialManifold
    (boundaryComplex 3 K) B (isCombinatorialManifold_boundaryComplex K hK) hB hBK
  intro x hx
  by_cases hxB : x ∈ B.space
  · have hend : x ∈ ({a, b} : Set E) := hAB.subset ⟨hx, hxB⟩
    rcases hend with hxa | hxb
    · exact hBd (hxa.symm ▸ ha)
    · exact hBd (hxb.symm ▸ hb)
  · exact subset_closure ⟨hA hx, hxB⟩

/-- The disk and the geometric double are actual outputs.  The only
path in the glued subsurface used here is the supplied continuous
relative endpoint homotopy representative. -/
theorem exists_disk_in_actual_partial_double
    (K B : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite B.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hB : IsCombinatorialManifoldWithBoundary 2 B)
    (hBK : B.faces ⊆ (boundaryComplex 3 K).faces)
    (hor : IsOrientable 3 K) (hconn : IsPreconnected B.space)
    (a b : B.space)
    (p : Path
      (ContinuousMap.inclusion
        (space_mono_of_faces_subset (hBK.trans (boundaryComplex_faces_subset 3 K))) a)
      (ContinuousMap.inclusion
        (space_mono_of_faces_subset (hBK.trans (boundaryComplex_faces_subset 3 K))) b))
    (q : Path a b)
    (hhom : p.Homotopic (q.map
      (ContinuousMap.inclusion
        (space_mono_of_faces_subset (hBK.trans (boundaryComplex_faces_subset 3 K)))).continuous))
    (hp : IsPLHomeomorphOn (pathValue p) (Icc (0 : ℝ) 1) (pathArc p))
    (hboundary : pathArc p ⊆ (boundaryComplex 3 K).space)
    (hinter : pathArc p ∩ B.space = {(a : E), (b : E)})
    (ha : (a : E) ∈ (boundaryComplex 2 B).space)
    (hb : (b : E) ∈ (boundaryComplex 2 B).space) :
    ∃ (D : Data K B) (A : Set (E × E × ℝ)) (r : (Fin 3 → ℝ) → E × E × ℝ),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) A ∧
      A ⊆ D.complex.space ∧
      A ∩ (boundaryComplex 3 D.complex).space =
        D.first '' pathArc p ∪ D.second '' pathArc p ∧
      r '' stdSimplexBoundary 2 = D.first '' pathArc p ∪ D.second '' pathArc p := by
  obtain ⟨D⟩ := exists_actual_double K B hK hB hBK
  letI : Finite D.complex.faces := D.complex_finite.to_subtype
  let i : C(B.space, K.space) := ContinuousMap.inclusion
    (space_mono_of_faces_subset (hBK.trans (boundaryComplex_faces_subset 3 K)))
  have h0 : D.firstMap (i a) = D.secondMap (i a) :=
    Subtype.ext (D.agree a.property)
  have h1 : D.firstMap (i b) = D.secondMap (i b) :=
    Subtype.ext (D.agree b.property)
  let pPos := p.map D.firstMap.continuous
  let pNeg := (p.map D.secondMap.continuous).cast h0 h1
  have hsame : (q.map i.continuous).map D.firstMap.continuous =
      ((q.map i.continuous).map D.secondMap.continuous).cast h0 h1 := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact D.agree (q t).property
  have hpaths : pPos.Homotopic pNeg := by
    apply (hhom.map D.firstMap).trans
    rw [hsame]
    exact ((hhom.map D.secondMap).pathCast h0 h1).symm
  have hvalPos : pathValue pPos = D.first ∘ pathValue p := rfl
  have hvalNeg : pathValue pNeg = D.second ∘ pathValue p := rfl
  have himagePos : pathArc pPos = D.first '' pathArc p := by
    change pathValue pPos '' Icc (0 : ℝ) 1 = D.first '' (pathValue p '' Icc (0 : ℝ) 1)
    rw [hvalPos, image_comp]
  have himageNeg : pathArc pNeg = D.second '' pathArc p := by
    change pathValue pNeg '' Icc (0 : ℝ) 1 = D.second '' (pathValue p '' Icc (0 : ℝ) 1)
    rw [hvalNeg, image_comp]
  have hpoly : IsPolyhedron (pathArc p) :=
    hp.isPiecewiseAffineOn.isPolyhedron_image isHPolytope_Icc.isPolyhedron
  have hpPos : IsPLHomeomorphOn (pathValue pPos) (Icc (0 : ℝ) 1) (pathArc pPos) := by
    rw [hvalPos, himagePos]
    exact hp.trans (D.first_pl.restrict hpoly (pathArc_subset p))
  have hpNeg : IsPLHomeomorphOn (pathValue pNeg) (Icc (0 : ℝ) 1) (pathArc pNeg) := by
    rw [hvalNeg, himageNeg]
    exact hp.trans (D.second_pl.restrict hpoly (pathArc_subset p))
  have hmeet : pathArc pPos ∩ pathArc pNeg =
      {((D.firstMap (i a)) : E × E × ℝ), ((D.firstMap (i b)) : E × E × ℝ)} := by
    change pathArc pPos ∩ pathArc pNeg = {D.first (a : E), D.first (b : E)}
    rw [himagePos, himageNeg, D.copy_images_inter (pathArc_subset p), hinter,
      image_pair]
  have hremaining := arc_subset_remaining_boundary hK hB hBK hboundary hinter ha hb
  have hboundaryD : pathArc pPos ∪ pathArc pNeg ⊆ (boundaryComplex 3 D.complex).space := by
    rw [himagePos, himageNeg, D.boundary_eq]
    exact union_subset_union (image_mono hremaining) (image_mono hremaining)
  have hDorient : IsOrientable 3 D.complex := D.orientable hK hor hconn
  obtain ⟨A, r, hr, hAD, hAB, hrB⟩ :=
    exists_proper_disk_of_homotopic_pl_arcs D.complex D.manifold hDorient
      pPos pNeg hpPos hpNeg hmeet hpaths hboundaryD
  refine ⟨D, A, r, hr, hAD, ?_, ?_⟩
  · exact hAB.trans (by rw [himagePos, himageNeg])
  · exact hrB.trans (by rw [himagePos, himageNeg])

end RauzyN4.ActualPartialDouble

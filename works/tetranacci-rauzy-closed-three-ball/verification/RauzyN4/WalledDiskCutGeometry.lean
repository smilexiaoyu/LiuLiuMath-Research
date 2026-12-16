import RauzyN4.WalledDiskRetainedWall
import RauzyN4.ActualProductRegluing

/-!
The complete wall of the same actual disk quarter-cut.  The retained
old wall and the two new disk faces meet along four actual interval
fibers.  Their maps agree there by the prescribed whole-rim prism,
and the target intersection is proved from the actual prism faces.
The final regluing restores every parameter of the original wall,
including the two strips removed by the cut.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism
open RauzyN4.WalledDiskPrism

namespace RauzyN4.WalledDiskCutGeometry

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : DecidableEq E3 := Classical.decEq _

abbrev band : Set ℝ := SurfaceProperArcBandCut.band
abbrev ends : Set ℝ := SurfaceProperArcBandCut.ends

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ} {Q : WalledArcDiskMarking.Data D B}
  {P : WalledDiskPrism.Data Q}

def newFaces (T : WalledDiskQuarterCut.Data P) : Set E3 :=
  T.cut.neighborhood.space ∩ T.cut.remainder.space

def walls (T : WalledDiskQuarterCut.Data P) : Set E3 :=
  WalledDiskRetainedWall.walls T ∪ newFaces T

private theorem ends_subset_interval : ends ⊆ I :=
  SurfaceProperArcBandCut.ends_subset_band.trans SurfaceProperArcBandCut.band_subset_interval

private theorem ends_polyhedron : IsPolyhedron ends := by
  change IsPolyhedron ({SurfaceProperArcBandCut.lower, SurfaceProperArcBandCut.upper} : Set ℝ)
  rw [← singleton_union]
  exact (isHPolytope_singleton SurfaceProperArcBandCut.lower).isPolyhedron.union
    (isHPolytope_singleton SurfaceProperArcBandCut.upper).isPolyhedron

theorem early_seam_subset_outer (P : WalledDiskPrism.Data Q) :
    SurfaceProperArcBandCut.seam P.earlyNormal ⊆ P.earlyRegion := by
  rintro x ⟨p, hp, rfl⟩
  exact P.early_product.bijOn.mapsTo ⟨hp.1, ends_subset_interval hp.2⟩

theorem early_seam_polyhedron (P : WalledDiskPrism.Data Q) :
    IsPolyhedron (SurfaceProperArcBandCut.seam P.earlyNormal) := by
  have hd : IsPolyhedron (I ×ˢ ends) := isHPolytope_Icc.isPolyhedron.prod ends_polyhedron
  exact (P.early_product.restrict hd (prod_mono subset_rfl ends_subset_interval)).isPiecewiseAffineOn.isPolyhedron_image hd

theorem early_middle_subset_outer (P : WalledDiskPrism.Data Q) :
    SurfaceProperArcBandCut.neighborhood P.earlyNormal ⊆ P.earlyRegion := by
  rintro x ⟨p, hp, rfl⟩
  exact P.early_product.bijOn.mapsTo ⟨hp.1, SurfaceProperArcBandCut.band_subset_interval hp.2⟩

theorem early_middle_polyhedron (P : WalledDiskPrism.Data Q) :
    IsPolyhedron (SurfaceProperArcBandCut.neighborhood P.earlyNormal) := by
  have hd : IsPolyhedron (I ×ˢ band) :=
    isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  exact (P.early_product.restrict hd
    (prod_mono subset_rfl SurfaceProperArcBandCut.band_subset_interval)).isPiecewiseAffineOn.isPolyhedron_image hd

theorem seam_longitudinal_product (T : WalledDiskQuarterCut.Data P) :
    IsPLHomeomorphOn P.longitudinalMap
      (SurfaceProperArcBandCut.seam P.earlyNormal ×ˢ I) (newFaces T) := by
  have h := P.longitudinal_product.restrict
    ((early_seam_polyhedron P).prod isHPolytope_Icc.isPolyhedron)
    (prod_mono (early_seam_subset_outer P) subset_rfl)
  have he : P.longitudinalMap ''
      (SurfaceProperArcBandCut.seam P.earlyNormal ×ˢ I) = newFaces T :=
    (P.longitudinal_subrectangle_image ends_subset_interval).trans T.seam.symm
  rwa [he] at h

theorem middle_longitudinal_product (T : WalledDiskQuarterCut.Data P) :
    IsPLHomeomorphOn P.longitudinalMap
      (SurfaceProperArcBandCut.neighborhood P.earlyNormal ×ˢ I) T.cut.neighborhood.space := by
  have h := P.longitudinal_product.restrict
    ((early_middle_polyhedron P).prod isHPolytope_Icc.isPolyhedron)
    (prod_mono (early_middle_subset_outer P) subset_rfl)
  have he : P.longitudinalMap ''
      (SurfaceProperArcBandCut.neighborhood P.earlyNormal ×ˢ I) = T.cut.neighborhood.space :=
    (P.longitudinal_subrectangle_image SurfaceProperArcBandCut.band_subset_interval).trans
      T.neighborhood_space.symm
  rwa [he] at h

private theorem seam_point_in_retained_boundary (T : WalledDiskQuarterCut.Data P)
    {x : E3} (hx : x ∈ SurfaceProperArcBandCut.seam P.earlyNormal)
    (hxB : x ∈ (boundaryComplex 2 D.early).space) :
    x ∈ WalledDiskRetainedWall.early P :=
  (T.earlyCut.old_boundary_trace' (fun _ hp => P.early_proper hp)).subset
    ⟨(T.earlyCut.seam_eq.symm.subset hx).2, hxB⟩

/-- The quarter-cut is a parameter of the record, so every field
below refers to exactly the cut used by the connectivity and π₁
consumers. -/
structure Data (T : WalledDiskQuarterCut.Data P) where
  wall : E3 × ℝ → E3
  wall_product : IsPLHomeomorphOn wall
    ((boundaryComplex 2 T.earlyCut.remainder).space ×ˢ I) (walls T)
  wall_zero : ∀ x ∈ (boundaryComplex 2 T.earlyCut.remainder).space, wall (x, 0) = x
  wall_one : wall '' ((boundaryComplex 2 T.earlyCut.remainder).space ×ˢ {(1 : ℝ)}) =
    (boundaryComplex 2 T.lateCut.remainder).space
  wall_early : walls T ∩ T.earlyCut.remainder.space =
    (boundaryComplex 2 T.earlyCut.remainder).space
  wall_late : walls T ∩ T.lateCut.remainder.space =
    (boundaryComplex 2 T.lateCut.remainder).space
  boundary_cover : (T.earlyCut.remainder.space ∪ T.lateCut.remainder.space) ∪ walls T =
    (boundaryComplex 3 T.cut.remainder).space
  old_wall_pointwise : EqOn wall D.wall (WalledDiskRetainedWall.early P ×ˢ I)
  new_wall_pointwise : EqOn wall P.longitudinalMap
    (SurfaceProperArcBandCut.seam P.earlyNormal ×ˢ I)

namespace Data

variable {T : WalledDiskQuarterCut.Data P}

abbrev quarter (_G : Data T) : WalledDiskQuarterCut.Data P := T

theorem walls_subset_remainder (G : Data T) : walls T ⊆ T.cut.remainder.space := by
  rintro x (hx | hx)
  · exact WalledDiskRetainedWall.walls_subset_remainder T hx
  · exact hx.2

end Data

/-- The overlap is not assumed disjoint: all four actual corner
fibers are retained, and both their domain and target incidence are
proved before applying the PL gluing theorem. -/
theorem exists_actual_geometry (T : WalledDiskQuarterCut.Data P) : Nonempty (Data T) := by
  let J₀ := SurfaceProperArcBandCut.seam P.earlyNormal
  let J₁ := SurfaceProperArcBandCut.seam P.lateNormal
  have hAbd : (boundaryComplex 2 T.earlyCut.remainder).space =
      WalledDiskRetainedWall.early P ∪ J₀ := T.earlyCut.boundary
  have hBbd : (boundaryComplex 2 T.lateCut.remainder).space =
      WalledDiskRetainedWall.late P ∪ J₁ := T.lateCut.boundary
  have hOld := WalledDiskRetainedWall.old_wall_product T
  have hNew := seam_longitudinal_product T
  have hagree : EqOn D.wall P.longitudinalMap
      ((WalledDiskRetainedWall.early P ×ˢ I) ∩ (J₀ ×ˢ I)) := by
    intro p hp
    exact (P.longitudinal_old_wall
      ⟨⟨early_seam_subset_outer P hp.2.1,
        WalledDiskRetainedWall.early_subset P hp.1.1⟩, hp.1.2⟩).symm
  have hsurj : SurjOn D.wall
      ((WalledDiskRetainedWall.early P ×ˢ I) ∩ (J₀ ×ˢ I))
      (WalledDiskRetainedWall.walls T ∩ newFaces T) := by
    intro y hy
    have hyOld := WalledDiskRetainedWall.walls_subset_old T hy.1
    have hyNew : y ∈ P.normalMap '' (Disk ×ˢ ends) := T.seam.subset hy.2
    have hyCorner := (P.normalBand_inter_walls ends_subset_interval).subset ⟨hyNew, hyOld⟩
    rcases hyCorner with ⟨⟨x, t⟩, ⟨⟨v, hv, rfl⟩, ht⟩, hye⟩ |
      ⟨⟨x, t⟩, ⟨⟨v, hv, rfl⟩, ht⟩, hye⟩
    · have hxJ : P.end0 v ∈ J₀ :=
        ⟨(0, v), ⟨by norm_num, hv⟩, P.early_end0 (ends_subset_interval hv)⟩
      have hxOld := seam_point_in_retained_boundary T hxJ (P.end0_boundary (ends_subset_interval hv))
      exact ⟨(P.end0 v, t), ⟨⟨hxOld, ht⟩, ⟨hxJ, ht⟩⟩, hye⟩
    · have hxJ : P.end1 v ∈ J₀ :=
        ⟨(1, v), ⟨by norm_num, hv⟩, P.early_end1 (ends_subset_interval hv)⟩
      have hxOld := seam_point_in_retained_boundary T hxJ (P.end1_boundary (ends_subset_interval hv))
      exact ⟨(P.end1 v, t), ⟨⟨hxOld, ht⟩, ⟨hxJ, ht⟩⟩, hye⟩
  obtain ⟨w, hw, hwOld, hwNew⟩ := exists_isPLHomeomorphOn_union
    ((WalledDiskRetainedWall.early_polyhedron P).prod isHPolytope_Icc.isPolyhedron)
    ((early_seam_polyhedron P).prod isHPolytope_Icc.isPolyhedron)
    hOld hNew hagree hsurj
  have hw' : IsPLHomeomorphOn w
      ((boundaryComplex 2 T.earlyCut.remainder).space ×ˢ I) (walls T) := by
    rw [hAbd, union_prod]
    exact hw
  have hw0 : ∀ x ∈ (boundaryComplex 2 T.earlyCut.remainder).space, w (x, 0) = x := by
    intro x hx
    rcases hAbd.subset hx with hxOld | hxNew
    · exact (hwOld ⟨hxOld, by norm_num⟩).trans
        (D.wall_zero x (WalledDiskRetainedWall.early_subset P hxOld))
    · exact (hwNew ⟨hxNew, by norm_num⟩).trans
        (P.longitudinal_lower (early_seam_subset_outer P hxNew))
  have hw1 : w '' ((boundaryComplex 2 T.earlyCut.remainder).space ×ˢ {(1 : ℝ)}) =
      (boundaryComplex 2 T.lateCut.remainder).space := by
    have hsub₀ : WalledDiskRetainedWall.early P ×ˢ {(1 : ℝ)} ⊆
        WalledDiskRetainedWall.early P ×ˢ I := by
      intro p hp
      exact ⟨hp.1, (show p.2 = 1 from hp.2).symm ▸ (by norm_num)⟩
    have hsub₁ : J₀ ×ˢ {(1 : ℝ)} ⊆ J₀ ×ˢ I := by
      intro p hp
      exact ⟨hp.1, (show p.2 = 1 from hp.2).symm ▸ (by norm_num)⟩
    rw [hAbd, union_prod, image_union, (hwOld.mono hsub₀).image_eq,
      (hwNew.mono hsub₁).image_eq, WalledDiskRetainedWall.old_wall_upper]
    exact (congrArg (fun Y => WalledDiskRetainedWall.late P ∪ Y)
      (P.longitudinal_subrectangle_upper ends_subset_interval)).trans hBbd.symm
  have hZA : newFaces T ∩ T.earlyCut.remainder.space = J₀ := by
    apply Subset.antisymm
    · rintro x ⟨hxZ, hxA⟩
      exact T.early_seam.subset ⟨hxZ.1, hxA⟩
    · intro x hx
      have hxA := T.early_seam.symm.subset hx
      exact ⟨⟨hxA.1, T.early_subset hxA.2⟩, hxA.2⟩
  have hZB : newFaces T ∩ T.lateCut.remainder.space = J₁ := by
    apply Subset.antisymm
    · rintro x ⟨hxZ, hxB⟩
      exact T.late_seam.subset ⟨hxZ.1, hxB⟩
    · intro x hx
      have hxB := T.late_seam.symm.subset hx
      exact ⟨⟨hxB.1, T.late_subset hxB.2⟩, hxB.2⟩
  have hwA : walls T ∩ T.earlyCut.remainder.space =
      (boundaryComplex 2 T.earlyCut.remainder).space := by
    rw [walls, union_inter_distrib_right, WalledDiskRetainedWall.old_wall_early T, hZA]
    exact hAbd.symm
  have hwB : walls T ∩ T.lateCut.remainder.space =
      (boundaryComplex 2 T.lateCut.remainder).space := by
    rw [walls, union_inter_distrib_right, WalledDiskRetainedWall.old_wall_late T, hZB]
    exact hBbd.symm
  have hcover : (T.earlyCut.remainder.space ∪ T.lateCut.remainder.space) ∪ walls T =
      (boundaryComplex 3 T.cut.remainder).space := by
    rw [T.cut.remainder_boundary, WalledDiskRetainedWall.old_boundary_closure T,
      ← T.cut.seam_eq]
    exact (union_assoc _ _ _).symm
  exact ⟨⟨w, hw', hw0, hw1, hwA, hwB, hcover, hwOld, hwNew⟩⟩

namespace Data

variable {T : WalledDiskQuarterCut.Data P}

/-- The removed old-wall strips are restored by the actual
longitudinal product, while the child's wall restores every retained
old-wall parameter.  All overlap comparisons are proved internally.
-/
theorem reglue_marked_product (G : Data T)
    {q : E3 × ℝ → E3}
    (hq : IsPLHomeomorphOn q (T.earlyCut.remainder.space ×ˢ I) T.cut.remainder.space)
    (hq0 : ∀ x ∈ T.earlyCut.remainder.space, q (x, 0) = x)
    (hq1 : q '' (T.earlyCut.remainder.space ×ˢ {(1 : ℝ)}) = T.lateCut.remainder.space)
    (hqw : EqOn q G.wall ((boundaryComplex 2 T.earlyCut.remainder).space ×ˢ I)) :
    D.HasMarkedProduct := by
  letI : Finite T.earlyCut.remainder.faces := T.earlyCut.finite_remainder.to_subtype
  have hAbd : (boundaryComplex 2 T.earlyCut.remainder).space =
      WalledDiskRetainedWall.early P ∪ SurfaceProperArcBandCut.seam P.earlyNormal :=
    T.earlyCut.boundary
  have hg := middle_longitudinal_product T
  have hg1 : P.longitudinalMap ''
      (SurfaceProperArcBandCut.neighborhood P.earlyNormal ×ˢ {(1 : ℝ)}) =
        SurfaceProperArcBandCut.neighborhood P.lateNormal :=
    P.longitudinal_subrectangle_upper SurfaceProperArcBandCut.band_subset_interval
  have hmeetSrc : T.earlyCut.remainder.space ∩
      SurfaceProperArcBandCut.neighborhood P.earlyNormal = SurfaceProperArcBandCut.seam P.earlyNormal :=
    (inter_comm _ _).trans T.earlyCut.seam_eq
  have hagree : EqOn q P.longitudinalMap
      ((T.earlyCut.remainder.space ∩ SurfaceProperArcBandCut.neighborhood P.earlyNormal) ×ˢ I) := by
    intro p hp
    have hx := hmeetSrc.subset hp.1
    exact (hqw ⟨hAbd.symm.subset (Or.inr hx), hp.2⟩).trans
      (G.new_wall_pointwise ⟨hx, hp.2⟩)
  have hNewImage : P.longitudinalMap ''
      (SurfaceProperArcBandCut.seam P.earlyNormal ×ˢ I) =
        T.cut.neighborhood.space ∩ T.cut.remainder.space :=
    (P.longitudinal_subrectangle_image ends_subset_interval).trans T.seam.symm
  have hmeet : T.cut.remainder.space ∩ T.cut.neighborhood.space =
      q '' ((T.earlyCut.remainder.space ∩ SurfaceProperArcBandCut.neighborhood P.earlyNormal) ×ˢ I) := by
    rw [hagree.image_eq, hmeetSrc, hNewImage, inter_comm]
  have hqwOld : EqOn q D.wall
      ((T.earlyCut.remainder.space ∩ (boundaryComplex 2 D.early).space) ×ˢ I) := by
    intro p hp
    have hx : p.1 ∈ WalledDiskRetainedWall.early P :=
      (T.earlyCut.old_boundary_trace' (fun _ h => P.early_proper h)).subset hp.1
    exact (hqw ⟨hAbd.symm.subset (Or.inl hx), hp.2⟩).trans
      (G.old_wall_pointwise ⟨hx, hp.2⟩)
  have hgwOld : EqOn P.longitudinalMap D.wall
      ((SurfaceProperArcBandCut.neighborhood P.earlyNormal ∩
        (boundaryComplex 2 D.early).space) ×ˢ I) := by
    intro p hp
    exact P.longitudinal_old_wall ⟨⟨early_middle_subset_outer P hp.1.1, hp.1.2⟩, hp.2⟩
  obtain ⟨H, hH, _, _, hH0, hH1, hHw⟩ := ActualProductRegluing.exists_actual_reglued_product
    (isPolyhedron_space T.earlyCut.remainder) (early_middle_polyhedron P)
    ((union_comm _ _).trans T.earlyCut.cover)
    ((union_comm _ _).trans T.cut.union_eq)
    ((union_comm _ _).trans T.lateCut.cover)
    hq hg hagree hmeet hq0
    (fun _ hx => P.longitudinal_lower (early_middle_subset_outer P hx)) hq1 hg1
    (boundaryComplex_space_subset 2 D.early) hqwOld hgwOld
  exact ⟨H, hH, hH0, hH1, hHw⟩

end Data

end RauzyN4.WalledDiskCutGeometry

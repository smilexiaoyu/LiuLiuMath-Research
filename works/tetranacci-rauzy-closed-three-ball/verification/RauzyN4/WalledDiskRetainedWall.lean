import RauzyN4.WalledDiskQuarterCut

/-!
The actual old wall left after the disk quarter-cut is still the
original wall map on the actual retained early boundary.  Its exact
closed image, upper trace and horizontal intersections are proved
from the same product and quarter-band identities.  Thus no old wall
is silently kept through a removed strip, and no new wall parameter
is substituted for its retained part.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism
open RauzyN4.WalledDiskPrism

namespace RauzyN4.WalledDiskRetainedWall

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

local instance : DecidableEq E3 := Classical.decEq _

private theorem image_closed_remainder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S T : Set E} {V : Set F} {f : E → F}
    (hf : IsPLHomeomorphOn f S V) (hS : IsCompact S) (hTS : T ⊆ S) :
    f '' closure (S \ T) = closure (V \ f '' T) := by
  have himage : f '' (S \ T) = V \ f '' T := by
    apply Subset.antisymm
    · rintro y ⟨x, ⟨hxS, hxT⟩, rfl⟩
      refine ⟨hf.bijOn.mapsTo hxS, ?_⟩
      rintro ⟨z, hzT, hze⟩
      exact hxT ((hf.bijOn.injOn (hTS hzT) hxS hze) ▸ hzT)
    · rintro y ⟨hyV, hyT⟩
      obtain ⟨x, hxS, hxy⟩ := hf.bijOn.surjOn hyV
      exact ⟨x, ⟨hxS, fun hxT => hyT ⟨x, hxT, hxy⟩⟩, hxy⟩
  rw [← himage]
  exact hf.image_closure hS sdiff_subset

abbrev band := SurfaceProperArcBandCut.band
abbrev ends := SurfaceProperArcBandCut.ends

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ} {Q : WalledArcDiskMarking.Data D B}
  {P : WalledDiskPrism.Data Q}

def early (P : WalledDiskPrism.Data Q) : Set E3 :=
  closure ((boundaryComplex 2 D.early).space \ SurfaceProperArcBandCut.neighborhood P.earlyNormal)

def late (P : WalledDiskPrism.Data Q) : Set E3 :=
  closure ((boundaryComplex 2 D.late).space \ SurfaceProperArcBandCut.neighborhood P.lateNormal)

def walls (T : WalledDiskQuarterCut.Data P) : Set E3 := closure (D.walls \ T.cut.neighborhood.space)

def removedEnds (P : WalledDiskPrism.Data Q) : Set E3 := P.end0 '' band ∪ P.end1 '' band

theorem early_subset (P : WalledDiskPrism.Data Q) : early P ⊆ (boundaryComplex 2 D.early).space := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite (boundaryComplex 2 D.early).faces := (boundaryComplex_faces_finite 2 D.early).to_subtype
  exact closure_minimal sdiff_subset (isPolyhedron_space (boundaryComplex 2 D.early)).isClosed

theorem late_subset (P : WalledDiskPrism.Data Q) : late P ⊆ (boundaryComplex 2 D.late).space := by
  letI : Finite D.late.faces := D.finite_late.to_subtype
  letI : Finite (boundaryComplex 2 D.late).faces := (boundaryComplex_faces_finite 2 D.late).to_subtype
  exact closure_minimal sdiff_subset (isPolyhedron_space (boundaryComplex 2 D.late)).isClosed

theorem removedEnds_subset (P : WalledDiskPrism.Data Q) :
    removedEnds P ⊆ (boundaryComplex 2 D.early).space := by
  rintro x (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
  · exact P.end0_boundary (SurfaceProperArcBandCut.band_subset_interval hv)
  · exact P.end1_boundary (SurfaceProperArcBandCut.band_subset_interval hv)

theorem early_boundaryTrace (P : WalledDiskPrism.Data Q) :
    SurfaceProperArcBandCut.boundaryTrace P.earlyNormal = removedEnds P := by
  apply Subset.antisymm
  · rintro x ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩
    rcases hs with hs0 | hs1
    · have hs0' : s = 0 := hs0
      rw [hs0', P.early_end0 (SurfaceProperArcBandCut.band_subset_interval hv)]
      exact Or.inl ⟨v, hv, rfl⟩
    · have hs1' : s = 1 := hs1
      rw [hs1', P.early_end1 (SurfaceProperArcBandCut.band_subset_interval hv)]
      exact Or.inr ⟨v, hv, rfl⟩
  · rintro x (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨(0, v), ⟨Or.inl rfl, hv⟩, P.early_end0 (SurfaceProperArcBandCut.band_subset_interval hv)⟩
    · exact ⟨(1, v), ⟨Or.inr rfl, hv⟩, P.early_end1 (SurfaceProperArcBandCut.band_subset_interval hv)⟩

theorem top_removedEnds (P : WalledDiskPrism.Data Q) :
    (fun x : E3 => D.wall (x, 1)) '' removedEnds P =
      SurfaceProperArcBandCut.boundaryTrace P.lateNormal := by
  apply Subset.antisymm
  · rintro y ⟨x, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩), rfl⟩
    · exact ⟨(0, v), ⟨Or.inl rfl, hv⟩, P.late_end0 (SurfaceProperArcBandCut.band_subset_interval hv)⟩
    · exact ⟨(1, v), ⟨Or.inr rfl, hv⟩, P.late_end1 (SurfaceProperArcBandCut.band_subset_interval hv)⟩
  · rintro y ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩
    rcases hs with hs0 | hs1
    · have hs0' : s = 0 := hs0
      rw [hs0']
      exact ⟨P.end0 v, Or.inl ⟨v, hv, rfl⟩,
        (P.late_end0 (SurfaceProperArcBandCut.band_subset_interval hv)).symm⟩
    · have hs1' : s = 1 := hs1
      rw [hs1']
      exact ⟨P.end1 v, Or.inr ⟨v, hv, rfl⟩,
        (P.late_end1 (SurfaceProperArcBandCut.band_subset_interval hv)).symm⟩

theorem early_eq (P : WalledDiskPrism.Data Q) :
    early P = closure ((boundaryComplex 2 D.early).space \ removedEnds P) := by
  have h := (SurfaceProperArcBandCut.boundaryTrace_eq_inter (fun _ hp => P.early_proper hp)).trans
    (early_boundaryTrace P)
  unfold early
  apply congrArg (closure : Set E3 → Set E3)
  rw [← h]
  ext x
  change (x ∈ (boundaryComplex 2 D.early).space ∧
      x ∉ SurfaceProperArcBandCut.neighborhood P.earlyNormal) ↔
    (x ∈ (boundaryComplex 2 D.early).space ∧
      ¬(x ∈ SurfaceProperArcBandCut.neighborhood P.earlyNormal ∧
        x ∈ (boundaryComplex 2 D.early).space))
  tauto

theorem late_eq (P : WalledDiskPrism.Data Q) :
    late P = closure ((boundaryComplex 2 D.late).space \ ((fun x : E3 => D.wall (x, 1)) '' removedEnds P)) := by
  rw [top_removedEnds P]
  have h := SurfaceProperArcBandCut.boundaryTrace_eq_inter (fun _ hp => P.late_proper hp)
  unfold late
  apply congrArg (closure : Set E3 → Set E3)
  rw [← h]
  ext x
  change (x ∈ (boundaryComplex 2 D.late).space ∧
      x ∉ SurfaceProperArcBandCut.neighborhood P.lateNormal) ↔
    (x ∈ (boundaryComplex 2 D.late).space ∧
      ¬(x ∈ SurfaceProperArcBandCut.neighborhood P.lateNormal ∧
        x ∈ (boundaryComplex 2 D.late).space))
  tauto

theorem early_polyhedron (P : WalledDiskPrism.Data Q) : IsPolyhedron (early P) := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite (boundaryComplex 2 D.early).faces := (boundaryComplex_faces_finite 2 D.early).to_subtype
  have hdom : IsPolyhedron (I ×ˢ band) := isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  have hband := (P.early_product.restrict hdom
    (prod_mono subset_rfl SurfaceProperArcBandCut.band_subset_interval)).isPiecewiseAffineOn.isPolyhedron_image hdom
  exact (isPolyhedron_space (boundaryComplex 2 D.early)).closure_sdiff hband

theorem early_in_remainder (T : WalledDiskQuarterCut.Data P) : early P ⊆ T.earlyCut.remainder.space := by
  intro x hx
  exact ((T.earlyCut.old_boundary_trace' (fun _ hp => P.early_proper hp)).symm.subset hx).1

theorem late_in_remainder (T : WalledDiskQuarterCut.Data P) : late P ⊆ T.lateCut.remainder.space := by
  intro x hx
  exact ((T.lateCut.old_boundary_trace' (fun _ hp => P.late_proper hp)).symm.subset hx).1

theorem walls_subset_old (T : WalledDiskQuarterCut.Data P) : walls T ⊆ D.walls := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite (boundaryComplex 2 D.early).faces := (boundaryComplex_faces_finite 2 D.early).to_subtype
  have hc : IsCompact ((boundaryComplex 2 D.early).space ×ˢ I) :=
    (isPolyhedron_space (boundaryComplex 2 D.early)).isCompact.prod isCompact_Icc
  have hw : IsClosed D.walls := by
    rw [← D.wall_product.image_eq]
    exact (hc.image_of_continuousOn D.wall_product.isPiecewiseAffineOn.continuousOn).isClosed
  exact closure_minimal sdiff_subset hw

theorem walls_subset_remainder (T : WalledDiskQuarterCut.Data P) : walls T ⊆ T.cut.remainder.space := by
  rw [T.cut.remainder_space]
  apply closure_mono
  rintro x ⟨hxW, hxCut⟩
  exact ⟨D.wall_subset hxW, hxCut⟩

theorem old_wall_image (T : WalledDiskQuarterCut.Data P) : D.wall '' (early P ×ˢ I) = walls T := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite (boundaryComplex 2 D.early).faces := (boundaryComplex_faces_finite 2 D.early).to_subtype
  have hcompact : IsCompact ((boundaryComplex 2 D.early).space ×ˢ I) :=
    (isPolyhedron_space (boundaryComplex 2 D.early)).isCompact.prod isCompact_Icc
  have himage := image_closed_remainder D.wall_product hcompact
    (prod_mono (removedEnds_subset P) (Subset.refl I))
  have hdiff : ((boundaryComplex 2 D.early).space ×ˢ I) \ (removedEnds P ×ˢ I) =
      ((boundaryComplex 2 D.early).space \ removedEnds P) ×ˢ I := by
    ext p
    simp only [mem_sdiff, mem_prod]
    tauto
  rw [hdiff, closure_prod_eq, isClosed_Icc.closure_eq, ← early_eq P] at himage
  have htrace : T.cut.neighborhood.space ∩ D.walls = D.wall '' (removedEnds P ×ˢ I) := by
    rw [T.old_wall_trace]
    change _ = D.wall '' ((P.end0 '' band ∪ P.end1 '' band) ×ˢ I)
    rw [union_prod, image_union]
  have htarget : D.walls \ D.wall '' (removedEnds P ×ˢ I) = D.walls \ T.cut.neighborhood.space := by
    rw [← htrace]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [htarget] at himage
  exact himage

theorem old_wall_product (T : WalledDiskQuarterCut.Data P) :
    IsPLHomeomorphOn D.wall (early P ×ˢ I) (walls T) := by
  have h := D.wall_product.restrict ((early_polyhedron P).prod isHPolytope_Icc.isPolyhedron)
    (prod_mono (early_subset P) subset_rfl)
  rwa [old_wall_image T] at h

theorem old_wall_upper : D.wall '' (early P ×ˢ {(1 : ℝ)}) = late P := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite (boundaryComplex 2 D.early).faces := (boundaryComplex_faces_finite 2 D.early).to_subtype
  have h := image_closed_remainder D.top_wall_parameter
    (isPolyhedron_space (boundaryComplex 2 D.early)).isCompact (removedEnds_subset P)
  rw [← early_eq P, ← late_eq P] at h
  rw [prod_singleton, image_image]
  exact h

theorem old_wall_early (T : WalledDiskQuarterCut.Data P) :
    walls T ∩ T.earlyCut.remainder.space = early P := by
  apply Subset.antisymm
  · rintro x ⟨hxW, hxE⟩
    have hxB := D.wall_early.subset ⟨walls_subset_old T hxW, T.earlyCut.remainder_subset hxE⟩
    exact (T.earlyCut.old_boundary_trace' (fun _ hp => P.early_proper hp)).subset ⟨hxE, hxB⟩
  · intro x hx
    exact ⟨(old_wall_image T).subset ⟨(x, 0), ⟨hx, by norm_num⟩,
      D.wall_zero x (early_subset P hx)⟩, early_in_remainder T hx⟩

theorem old_wall_late (T : WalledDiskQuarterCut.Data P) :
    walls T ∩ T.lateCut.remainder.space = late P := by
  apply Subset.antisymm
  · rintro x ⟨hxW, hxL⟩
    have hxB := D.wall_late.subset ⟨walls_subset_old T hxW, T.lateCut.remainder_subset hxL⟩
    exact (T.lateCut.old_boundary_trace' (fun _ hp => P.late_proper hp)).subset ⟨hxL, hxB⟩
  · intro x hx
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, hye⟩ := (old_wall_upper (P := P)).symm.subset hx
    have ht1 : t = 1 := ht
    exact ⟨(old_wall_image T).subset ⟨(y, t), ⟨hy, ht1.symm ▸ (by norm_num)⟩, hye⟩,
      late_in_remainder T hx⟩

theorem old_boundary_closure (T : WalledDiskQuarterCut.Data P) :
    closure ((boundaryComplex 3 D.carrier).space \ T.cut.neighborhood.space) =
      (T.earlyCut.remainder.space ∪ T.lateCut.remainder.space) ∪ walls T := by
  have hdiff : (boundaryComplex 3 D.carrier).space \ T.cut.neighborhood.space =
      ((D.early.space \ SurfaceProperArcBandCut.neighborhood P.earlyNormal) ∪
        (D.late.space \ SurfaceProperArcBandCut.neighborhood P.lateNormal)) ∪
      (D.walls \ T.cut.neighborhood.space) := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxT⟩
      rcases D.boundary_cover.symm.subset hxB with (hxE | hxL) | hxW
      · exact Or.inl (Or.inl ⟨hxE, fun hx => hxT (T.early_trace.symm.subset hx).1⟩)
      · exact Or.inl (Or.inr ⟨hxL, fun hx => hxT (T.late_trace.symm.subset hx).1⟩)
      · exact Or.inr ⟨hxW, hxT⟩
    · rintro x ((⟨hxE, hxBand⟩ | ⟨hxL, hxBand⟩) | ⟨hxW, hxT⟩)
      · exact ⟨D.early_boundary hxE, fun hxT => hxBand (T.early_trace.subset ⟨hxT, hxE⟩)⟩
      · exact ⟨D.late_boundary hxL, fun hxT => hxBand (T.late_trace.subset ⟨hxT, hxL⟩)⟩
      · exact ⟨D.boundary_cover.subset (Or.inr hxW), hxT⟩
  rw [hdiff, closure_union, closure_union,
    ← T.earlyCut.remainder_space, ← T.lateCut.remainder_space]
  rfl

end RauzyN4.WalledDiskRetainedWall

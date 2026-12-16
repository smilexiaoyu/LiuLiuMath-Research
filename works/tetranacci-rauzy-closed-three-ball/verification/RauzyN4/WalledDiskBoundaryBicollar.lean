import RauzyN4.WalledDiskBoundaryStrips
import RauzyN4.PLRectangleConcatenation

/-!
The whole boundary of the actual marked disk has an internally produced
bicollar in the actual boundary surface.  Its two wall pieces remain
exact products for the original wall map at every old height.  The
early strip is aligned by orientability of the actual ambient boundary,
not by an assumed compatibility of its two endpoint parameters.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism
open RauzyN4.SurfaceStripEndMatching

namespace RauzyN4.WalledDiskBoundaryBicollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local instance : DecidableEq E3 := Classical.decEq _

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2

def wallRegion (D : WalledSurfaceCobordism.Data) (T : Set E3) : Set E3 :=
  D.wall '' (T ×ˢ I)

theorem wallRegion_subset (D : WalledSurfaceCobordism.Data) {T : Set E3}
    (hT : T ⊆ (boundaryComplex 2 D.early).space) : wallRegion D T ⊆ D.walls := by
  rintro y ⟨p, hp, rfl⟩
  exact D.wall_product.bijOn.mapsTo ⟨hT hp.1, hp.2⟩

theorem wallRegion_inter_early (D : WalledSurfaceCobordism.Data) {T : Set E3}
    (hT : T ⊆ (boundaryComplex 2 D.early).space) :
    wallRegion D T ∩ D.early.space = T := by
  apply Subset.antisymm
  · rintro x ⟨⟨p, hp, hpx⟩, hxE⟩
    have hxWall : x ∈ D.walls := hpx ▸ D.wall_product.bijOn.mapsTo ⟨hT hp.1, hp.2⟩
    have hxBd := D.wall_early.subset ⟨hxWall, hxE⟩
    have he := D.wall_product.bijOn.injOn ⟨hT hp.1, hp.2⟩
      ⟨hxBd, by norm_num⟩ (hpx.trans (D.wall_zero x hxBd).symm)
    have hpx1 : p.1 = x := congrArg Prod.fst he
    exact hpx1 ▸ hp.1
  · intro x hx
    exact ⟨⟨(x, 0), ⟨hx, by norm_num⟩, D.wall_zero x (hT hx)⟩,
      boundaryComplex_space_subset 2 D.early (hT hx)⟩

theorem wallRegion_inter_late (D : WalledSurfaceCobordism.Data) {T : Set E3}
    (hT : T ⊆ (boundaryComplex 2 D.early).space) :
    wallRegion D T ∩ D.late.space = (fun x : E3 => D.wall (x, 1)) '' T := by
  apply Subset.antisymm
  · rintro x ⟨⟨p, hp, hpx⟩, hxL⟩
    have hxWall : x ∈ D.walls := hpx ▸ D.wall_product.bijOn.mapsTo ⟨hT hp.1, hp.2⟩
    have hxBd := D.wall_late.subset ⟨hxWall, hxL⟩
    obtain ⟨y, hy, hyx⟩ := D.top_wall_parameter.bijOn.surjOn hxBd
    have he := D.wall_product.bijOn.injOn ⟨hT hp.1, hp.2⟩
      ⟨hy, by norm_num⟩ (hpx.trans hyx.symm)
    have htime : p.2 = 1 := congrArg Prod.snd he
    have hp1 : p = (p.1, 1) := Prod.ext rfl htime
    exact ⟨p.1, hp.1, (congrArg D.wall hp1).symm.trans hpx⟩
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨⟨(y, 1), ⟨hy, by norm_num⟩, rfl⟩,
      boundaryComplex_space_subset 2 D.late (D.top_wall_parameter.bijOn.mapsTo (hT hy))⟩

private theorem wall_strip_product (D : WalledSurfaceCobordism.Data)
    {T : Set E3} {d : ℝ → E3}
    (hd : IsPLHomeomorphOn d J T) (hT : T ⊆ (boundaryComplex 2 D.early).space) :
    IsPLHomeomorphOn (fun p : ℝ × ℝ => D.wall (d p.2, p.1)) Rect (wallRegion D T) := by
  have hTpoly : IsPolyhedron T :=
    ((isPLBall_Icc (by norm_num : (-1 : ℝ) < 1)).of_isPLHomeomorphOn hd).isPolyhedron
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) I I :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  exact ((TwoStripMonodromy.swap_rectangle 0 1 (-1) 1).trans (hd.prodMap hid)).trans
    (D.wall_product.restrict (hTpoly.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono hT subset_rfl))

private theorem wallRegions_disjoint (D : WalledSurfaceCobordism.Data) {T U : Set E3}
    (hT : T ⊆ (boundaryComplex 2 D.early).space)
    (hU : U ⊆ (boundaryComplex 2 D.early).space) (hdis : Disjoint T U) :
    Disjoint (wallRegion D T) (wallRegion D U) := by
  apply disjoint_left.mpr
  rintro y ⟨p, hp, hpy⟩ ⟨q, hq, hqy⟩
  have he := D.wall_product.bijOn.injOn ⟨hT hp.1, hp.2⟩ ⟨hU hq.1, hq.2⟩
    (hpy.trans hqy.symm)
  exact disjoint_left.mp hdis hp.1 ((congrArg Prod.fst he).symm ▸ hq.1)

private theorem boundary_orientable (D : WalledSurfaceCobordism.Data) :
    letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
    letI : Finite (boundaryComplex 3 D.carrier).faces :=
      (boundaryComplex_faces_finite 3 D.carrier).to_subtype
    IsOrientable 2 (boundaryComplex 3 D.carrier) := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite (boundaryComplex 3 D.carrier).faces :=
    (boundaryComplex_faces_finite 3 D.carrier).to_subtype
  obtain ⟨T, _, hTcard, hDT⟩ := exists_affineIndependent_openSimplex_superset 3
    (by simp [E3]) (isPolyhedron_space D.carrier).isCompact.isBounded
  have hor : IsOrientable 3 D.carrier :=
    isOrientable_of_space_subset_convexHull D.carrier D.manifold T hTcard
      (hDT.trans (openSimplex_subset_convexHull T))
  exact IsOrientable.boundary D.carrier D.manifold hor

structure Data {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
    {B : WalledArcBoundary.Data D A γ} (Q : WalledArcDiskMarking.Data D B) where
  strips : WalledDiskBoundaryStrips.Data Q
  early : ℝ × ℝ → E3
  early_product : IsPLHomeomorphOn early Rect strips.earlyRegion
  early_center : ∀ t ∈ I, early (t, 0) = Q.earlyArc t
  early_proper : ∀ p ∈ Rect,
    early p ∈ (boundaryComplex 2 D.early).space ↔ p.1 = 0 ∨ p.1 = 1
  early_end0 : ∀ s ∈ J, early (0, s) = strips.end0 s
  early_end1 : ∀ s ∈ J, early (1, s) = strips.end1 s
  map : E3 × ℝ → E3
  product : IsPLHomeomorphOn map ((Q.diskParameter '' Circle) ×ˢ J)
    (strips.earlyRegion ∪ ((wallRegion D (endImage strips.early 0) ∪ strips.lateRegion) ∪
      wallRegion D (endImage strips.early 1)))
  in_boundary : strips.earlyRegion ∪
      ((wallRegion D (endImage strips.early 0) ∪ strips.lateRegion) ∪
        wallRegion D (endImage strips.early 1)) ⊆ (boundaryComplex 3 D.carrier).space
  middle : ∀ x ∈ Q.diskParameter '' Circle, map (x, 0) = x
  on_early : ∀ t ∈ I, ∀ s ∈ J, map (Q.earlyArc t, s) = early (t, s)
  on_late : ∀ t ∈ I, ∀ s ∈ J, map (γ t, s) = strips.late (t, s)
  on_left : ∀ t ∈ I, ∀ s ∈ J,
    map (D.wall (B.a, t), s) = D.wall (strips.end0 s, t)
  on_right : ∀ t ∈ I, ∀ s ∈ J,
    map (D.wall (B.b, t), s) = D.wall (strips.end1 s, t)

/-- The actual three-piece complementary strip is assembled first;
the actual boundary surface then supplies the only orientation fact
needed to close it to the early strip. -/
theorem exists_of_actual_strips
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) (Q : WalledArcDiskMarking.Data D B)
    (S : WalledDiskBoundaryStrips.Data Q) : Nonempty (Data Q) := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite (boundaryComplex 3 D.carrier).faces :=
    (boundaryComplex_faces_finite 3 D.carrier).to_subtype
  have h0 : (0 : ℝ) ∈ I := by norm_num
  have h1 : (1 : ℝ) ∈ I := by norm_num
  have hz : (0 : ℝ) ∈ J := by norm_num
  have hT₀ : endImage S.early 0 ⊆ (boundaryComplex 2 D.early).space := by
    rintro y ⟨u, hu, rfl⟩
    exact (S.early_proper (0, u) ⟨h0, hu⟩).mpr (Or.inl rfl)
  have hT₁ : endImage S.early 1 ⊆ (boundaryComplex 2 D.early).space := by
    rintro y ⟨u, hu, rfl⟩
    exact (S.early_proper (1, u) ⟨h1, hu⟩).mpr (Or.inr rfl)
  let P₀ := wallRegion D (endImage S.early 0)
  let P₁ := wallRegion D (endImage S.early 1)
  let L₀ : ℝ × ℝ → E3 := fun p => D.wall (S.end0 p.2, p.1)
  let L₁ : ℝ × ℝ → E3 := fun p => D.wall (S.end1 p.2, 1 - p.1)
  have hL₀ : IsPLHomeomorphOn L₀ Rect P₀ := wall_strip_product D S.end0_product hT₀
  have hId : IsPLHomeomorphOn (id : ℝ → ℝ) I I :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  have hrev : IsPLHomeomorphOn (fun t : ℝ => 1 - t) I I :=
    isPLHomeomorphOn_comp_one_sub hId
  have hL₁ : IsPLHomeomorphOn L₁ Rect P₁ :=
    (hrev.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans
      (wall_strip_product D S.end1_product hT₁)
  have hPdis : Disjoint P₀ P₁ := wallRegions_disjoint D hT₀ hT₁ S.end_disjoint
  have htop₀ : (fun x : E3 => D.wall (x, 1)) '' endImage S.early 0 =
      endImage S.late 0 := by
    rw [← S.end0_product.image_eq, image_image]
    exact (show EqOn (fun s : ℝ => D.wall (S.end0 s, 1))
      (fun s : ℝ => S.late (0, s)) J from S.end0_top).image_eq
  have htop₁ : (fun x : E3 => D.wall (x, 1)) '' endImage S.early 1 =
      endImage S.late 1 := by
    rw [← S.end1_product.image_eq, image_image]
    exact (show EqOn (fun s : ℝ => D.wall (S.end1 s, 1))
      (fun s : ℝ => S.late (1, s)) J from S.end1_top).image_eq
  have hPL₀ : P₀ ∩ S.lateRegion = endImage S.late 0 := by
    have h := (wallRegion_inter_late D hT₀).trans htop₀
    apply Subset.antisymm
    · intro x hx
      exact h.subset ⟨hx.1, S.late_subset hx.2⟩
    · intro x hx
      obtain ⟨s, hs, hse⟩ := hx
      exact ⟨(h.symm.subset ⟨s, hs, hse⟩).1,
        hse ▸ S.late_product.bijOn.mapsTo ⟨h0, hs⟩⟩
  have hPL₁ : P₁ ∩ S.lateRegion = endImage S.late 1 := by
    have h := (wallRegion_inter_late D hT₁).trans htop₁
    apply Subset.antisymm
    · intro x hx
      exact h.subset ⟨hx.1, S.late_subset hx.2⟩
    · intro x hx
      obtain ⟨s, hs, hse⟩ := hx
      exact ⟨(h.symm.subset ⟨s, hs, hse⟩).1,
        hse ▸ S.late_product.bijOn.mapsTo ⟨h1, hs⟩⟩
  have hL₀end (s : ℝ) (hs : s ∈ J) : L₀ (1, s) = S.late (0, s) := S.end0_top s hs
  have hL₁end (s : ℝ) (hs : s ∈ J) : L₁ (0, s) = S.late (1, s) := by
    change D.wall (S.end1 s, 1 - 0) = S.late (1, s)
    rw [sub_zero]
    exact S.end1_top s hs
  have hE₀ : endImage L₀ 1 = endImage S.late 0 :=
    (show EqOn (fun s : ℝ => L₀ (1, s)) (fun s : ℝ => S.late (0, s)) J from hL₀end).image_eq
  obtain ⟨C, hC, hCleft, hCright⟩ := PLRectangleConcatenation.exists_concat_with_parameters
    hL₀ S.late_product hL₀end (hPL₀.trans hE₀.symm)
  have hC1 (s : ℝ) (hs : s ∈ J) : C (1, s) = S.late (1, s) := by
    have h := hCright 1 h1 s hs
    norm_num at h
    exact h
  have hCend : endImage C 1 = endImage S.late 1 :=
    (show EqOn (fun s : ℝ => C (1, s)) (fun s : ℝ => S.late (1, s)) J from hC1).image_eq
  have hCmeet : (P₀ ∪ S.lateRegion) ∩ P₁ = endImage C 1 := by
    have hdist : (P₀ ∪ S.lateRegion) ∩ P₁ = (P₀ ∩ P₁) ∪ (S.lateRegion ∩ P₁) := by
      ext x
      simp only [mem_inter_iff, mem_union]
      tauto
    rw [hdist, disjoint_iff_inter_eq_empty.mp hPdis, empty_union,
      inter_comm S.lateRegion P₁, hPL₁]
    exact hCend.symm
  obtain ⟨G, hG, hGleft, hGright⟩ := PLRectangleConcatenation.exists_concat_with_parameters
    hC hL₁ (fun s hs => (hC1 s hs).trans (hL₁end s hs).symm) hCmeet
  have hG0 (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ J) :
      G (t / 4, s) = D.wall (S.end0 s, t) := by
    have ht2 : t / 2 ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show t / 4 = (t / 2) / 2 by ring, hGleft _ ht2 s hs, hCleft t ht s hs]
  have hGm (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ J) :
      G ((t + 1) / 4, s) = S.late (t, s) := by
    have ht2 : (t + 1) / 2 ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show (t + 1) / 4 = ((t + 1) / 2) / 2 by ring,
      hGleft _ ht2 s hs, hCright t ht s hs]
  have hG1 (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ J) :
      G ((t + 1) / 2, s) = D.wall (S.end1 s, 1 - t) := hGright t ht s hs
  have hGcore : ∀ t ∈ I, G (t, 0) = B.parameter t := by
    apply PLRectangleConcatenation.eqOn_of_three_pieces
    · intro t ht
      rw [hG0 t ht 0 hz, S.end0_zero, B.first_piece t ht]
    · intro t ht
      rw [hGm t ht 0 hz, S.late_center t ht, B.middle_piece t ht]
    · intro t ht
      rw [hG1 t ht 0 hz, S.end1_zero, B.last_piece t ht]
  have hGa (s : ℝ) (hs : s ∈ J) : G (0, s) = S.end0 s := by
    have h := hG0 0 h0 s hs
    norm_num at h
    exact h.trans (D.wall_zero _ (S.end0_boundary hs))
  have hGb (s : ℝ) (hs : s ∈ J) : G (1, s) = S.end1 s := by
    have h := hG1 1 h1 s hs
    norm_num at h
    exact h.trans (D.wall_zero _ (S.end1_boundary hs))
  have hGend0 : endImage G 0 = endImage S.early 0 :=
    (show EqOn (fun s : ℝ => G (0, s)) S.end0 J from hGa).image_eq.trans S.end0_product.image_eq
  have hGend1 : endImage G 1 = endImage S.early 1 :=
    (show EqOn (fun s : ℝ => G (1, s)) S.end1 J from hGb).image_eq.trans S.end1_product.image_eq
  have hmeet : S.earlyRegion ∩ ((P₀ ∪ S.lateRegion) ∪ P₁) =
      endImage S.early 0 ∪ endImage S.early 1 := by
    apply Subset.antisymm
    · rintro x ⟨hxE, (hx₀ | hxL) | hx₁⟩
      · exact Or.inl ((wallRegion_inter_early D hT₀).subset ⟨hx₀, S.early_subset hxE⟩)
      · exact (disjoint_left.mp D.disjoint_faces (S.early_subset hxE) (S.late_subset hxL)).elim
      · exact Or.inr ((wallRegion_inter_early D hT₁).subset ⟨hx₁, S.early_subset hxE⟩)
    · rintro x (hx₀ | hx₁)
      · obtain ⟨s, hs, hse⟩ := hx₀
        exact ⟨hse ▸ S.early_product.bijOn.mapsTo ⟨h0, hs⟩,
          Or.inl (Or.inl ((wallRegion_inter_early D hT₀).symm.subset ⟨s, hs, hse⟩).1)⟩
      · obtain ⟨s, hs, hse⟩ := hx₁
        exact ⟨hse ▸ S.early_product.bijOn.mapsTo ⟨h1, hs⟩,
          Or.inr ((wallRegion_inter_early D hT₁).symm.subset ⟨s, hs, hse⟩).1⟩
  let K := boundaryComplex 3 D.carrier
  have hK := isCombinatorialManifold_boundaryComplex D.carrier D.manifold
  have hEK : S.earlyRegion ⊆ K.space := S.early_subset.trans D.early_boundary
  have hGK : (P₀ ∪ S.lateRegion) ∪ P₁ ⊆ K.space := by
    refine union_subset (union_subset ?_ (S.late_subset.trans D.late_boundary)) ?_
    · exact (wallRegion_subset D hT₀).trans (subset_union_right.trans D.boundary_cover.subset)
    · exact (wallRegion_subset D hT₁).trans (subset_union_right.trans D.boundary_cover.subset)
  have hc0 : S.early (0, 0) = G (0, 0) :=
    ((S.early_center 0 h0).trans Q.early_zero).trans ((hGcore 0 h0).trans B.zero).symm
  have hc1 : S.early (1, 0) = G (1, 0) :=
    ((S.early_center 1 h1).trans Q.early_one).trans ((hGcore 1 h1).trans B.one).symm
  obtain ⟨E, hE, hEcore, hE0, hE1⟩ := TwoStripBicollar.exists_aligned_first_strip
    K hK.isCombinatorialManifoldWithBoundary (boundary_orientable D)
    S.early_product hG hEK hGK hGend0 hGend1 hc0 hc1 hmeet
  have hEndE0 : endImage E 0 = endImage S.early 0 :=
    (show EqOn (fun s : ℝ => E (0, s)) (fun s : ℝ => G (0, s)) J from hE0).image_eq.trans hGend0
  have hEndE1 : endImage E 1 = endImage S.early 1 :=
    (show EqOn (fun s : ℝ => E (1, s)) (fun s : ℝ => G (1, s)) J from hE1).image_eq.trans hGend1
  have hmeet' : S.earlyRegion ∩ ((P₀ ∪ S.lateRegion) ∪ P₁) = endImage E 0 ∪ endImage E 1 := by
    rw [hEndE0, hEndE1]
    exact hmeet
  obtain ⟨ρ, -, hρ, hρ0, hρE, hρG⟩ :=
    TwoStripBicollar.bicollar_of_aligned_strips hE hG hE0 hE1 hmeet'
  have hEfull (t : ℝ) (ht : t ∈ I) : E (t, 0) = Q.earlyArc t :=
    (hEcore t ht).trans (S.early_center t ht)
  have hErim : TwoStripBicollar.coreImage E = Q.earlyArc '' I :=
    (show EqOn (fun t : ℝ => E (t, 0)) Q.earlyArc I from hEfull).image_eq
  have hGrim : TwoStripBicollar.coreImage G = B.parameter '' I :=
    (show EqOn (fun t : ℝ => G (t, 0)) B.parameter I from hGcore).image_eq
  have hrim : TwoStripBicollar.coreImage E ∪ TwoStripBicollar.coreImage G =
      Q.diskParameter '' Circle := by
    rw [hErim, hGrim]
    exact Q.disk_boundary.symm
  rw [hrim] at hρ hρ0
  have hEproper (p : ℝ × ℝ) (hp : p ∈ Rect) :
      E p ∈ (boundaryComplex 2 D.early).space ↔ p.1 = 0 ∨ p.1 = 1 := by
    constructor
    · intro hpb
      obtain ⟨q, hq, hqe⟩ := S.early_product.bijOn.surjOn (hE.bijOn.mapsTo hp)
      have hqb : S.early q ∈ (boundaryComplex 2 D.early).space := hqe.symm ▸ hpb
      rcases (S.early_proper q hq).mp hqb with hq0 | hq1
      · have hx : E p ∈ endImage S.early 0 :=
          ⟨q.2, hq.2, (congrArg S.early (show q = (0, q.2) from Prod.ext hq0 rfl)).symm.trans hqe⟩
        obtain ⟨s, hs, hse⟩ := hEndE0.symm.subset hx
        exact Or.inl (congrArg Prod.fst (hE.bijOn.injOn ⟨h0, hs⟩ hp hse)).symm
      · have hx : E p ∈ endImage S.early 1 :=
          ⟨q.2, hq.2, (congrArg S.early (show q = (1, q.2) from Prod.ext hq1 rfl)).symm.trans hqe⟩
        obtain ⟨s, hs, hse⟩ := hEndE1.symm.subset hx
        exact Or.inr (congrArg Prod.fst (hE.bijOn.injOn ⟨h1, hs⟩ hp hse)).symm
    · rintro (hp0 | hp1)
      · have hx : E p ∈ endImage E 0 :=
          ⟨p.2, hp.2, (congrArg E (show p = (0, p.2) from Prod.ext hp0 rfl)).symm⟩
        exact hT₀ (hEndE0.subset hx)
      · have hx : E p ∈ endImage E 1 :=
          ⟨p.2, hp.2, (congrArg E (show p = (1, p.2) from Prod.ext hp1 rfl)).symm⟩
        exact hT₁ (hEndE1.subset hx)
  have hρβ (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ J) :
      ρ (B.parameter t, s) = G (t, s) := by
    rw [← hGcore t ht]
    exact hρG t ht s hs
  refine ⟨{
    strips := S
    early := E
    early_product := hE
    early_center := hEfull
    early_proper := hEproper
    early_end0 := fun s hs => (hE0 s hs).trans (hGa s hs)
    early_end1 := fun s hs => (hE1 s hs).trans (hGb s hs)
    map := ρ
    product := hρ
    in_boundary := union_subset hEK hGK
    middle := hρ0
    on_early := ?_
    on_late := ?_
    on_left := ?_
    on_right := ?_ }⟩
  · intro t ht s hs
    rw [← hEfull t ht]
    exact hρE t ht s hs
  · intro t ht s hs
    have ht' : (t + 1) / 4 ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := hρβ _ ht' s hs
    rw [B.middle_piece t ht, hGm t ht s hs] at h
    exact h
  · intro t ht s hs
    have ht' : t / 4 ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := hρβ _ ht' s hs
    rw [B.first_piece t ht, hG0 t ht s hs] at h
    exact h
  · intro t ht s hs
    have htr : 1 - t ∈ I := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have ht' : ((1 - t) + 1) / 2 ∈ I := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := hρβ _ ht' s hs
    rw [B.last_piece (1 - t) htr, hG1 (1 - t) htr s hs,
      show 1 - (1 - t) = t by ring] at h
    exact h

/-- The marked disk and original late arc alone produce its whole
adapted boundary bicollar, including both original wall parameters. -/
theorem exists_actual_bicollar
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) (Q : WalledArcDiskMarking.Data D B)
    (hγ : IsPLHomeomorphOn γ I A) (hAL : A ⊆ D.late.space)
    (hproper : A ∩ (boundaryComplex 2 D.late).space = {γ 0, γ 1}) :
    Nonempty (Data Q) := by
  obtain ⟨S⟩ := WalledDiskBoundaryStrips.exists_actual_matching_strips D B Q hγ hAL hproper
  exact exists_of_actual_strips D B Q S

end RauzyN4.WalledDiskBoundaryBicollar

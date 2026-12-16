import RauzyN4.ActualDiskEndpointLinks
import RauzyN4.ConeRayPlane
import RauzyN4.TwoEndpointProtectedTransversality

/-!
The actual once-crossing link arc supplies the normal endpoint fold.
Its coned finite complex has a real two-coface model on the inner ray.
The positive and negative cofaces are selected from the actual two
closed sides, using the affine seam plane produced from the nonvertex
link crossing.  No crossing, tangent plane, or signed coface is input.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualConeArcFold

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local instance : DecidableEq E3 := Classical.decEq _

open TwoEndpointProtectedTransversality

private theorem halfPlane_span {w u z : E3} :
    (∃ a ∈ Submodule.span ℝ ({w} : Set E3), ∃ b : ℝ,
      0 ≤ b ∧ z = a + b • u) ↔ z ∈ FoldCrossingStability.halfPlane w u := by
  constructor
  · rintro ⟨a, ha, b, hb, hz⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨t, b, hb, hz.symm⟩
  · rintro ⟨t, b, hb, hz⟩
    exact ⟨t • w, Submodule.smul_mem _ t (Submodule.subset_span rfl), b, hb, hz.symm⟩

/-- Actual finite cofaces are oriented by actual height limits.  A
one-coface boundary model is excluded internally by the two signs. -/
private theorem exists_fold_of_actual_edge_limits
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {p c z : E3} (hpc : p ≠ c) (hedge : ({p, c} : Finset E3) ∈ K.faces)
    (hz : z ∈ openSimplex ({p, c} : Finset E3))
    (ℓ : E3 →L[ℝ] ℝ) (haxis : ℓ (c - p) = 0)
    (hpos : z ∈ closure (K.space ∩ {y | 0 < ℓ (y - z)}))
    (hneg : z ∈ closure (K.space ∩ {y | ℓ (y - z) < 0})) :
    ∃ u v : E3, 0 < ℓ u ∧ ℓ v < 0 ∧
      ∀ᶠ y in 𝓝 z, y ∈ K.space ↔
        y - z ∈ FoldCrossingStability.foldCarrier (c - p) u v := by
  let edge : Finset E3 := {p, c}
  have hcard : edge.card = 2 := by simp only [edge, Finset.card_pair hpc]
  have hbound : ∀ s ∈ K.faces, edge ⊆ s → s.card ≤ edge.card + 1 := by
    intro s hs _
    rw [hcard]
    exact hK.card_le K hs
  have hS : vectorSpan ℝ (edge : Set E3) = Submodule.span ℝ ({c - p} : Set E3) := by
    simp only [edge, Finset.coe_pair, vectorSpan_pair_rev, vsub_eq_sub]
  have hSzero : ∀ a ∈ vectorSpan ℝ (edge : Set E3), ℓ a = 0 := by
    intro a ha
    rw [hS] at ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [map_smul, haxis, smul_zero]
  have hcofaces := hK.codimension_one_cofaces K hedge hcard
  have hex : ∃ a, a ∉ edge ∧ insert a edge ∈ K.faces := by
    rcases hcofaces with ⟨a, ha⟩ | ⟨a, b, -, hab⟩
    · exact ⟨a, ha.symm.subset rfl⟩
    · exact ⟨a, hab.symm.subset (Or.inl rfl)⟩
  have hlocal := eventually_mem_space_iff_mem_codimension_one_cone K hedge hbound hex hz
  obtain ⟨yp, hyp, hypLoc⟩ := ((mem_closure_iff_frequently.mp hpos).and_eventually hlocal).exists
  obtain ⟨yn, hyn, hynLoc⟩ := ((mem_closure_iff_frequently.mp hneg).and_eventually hlocal).exists
  obtain ⟨ap, hapNot, hapFace, sp, hsp, rp, hrp, hypEq⟩ := hypLoc.mp hyp.1
  obtain ⟨an, hanNot, hanFace, sn, hsn, rn, hrn, hynEq⟩ := hynLoc.mp hyn.1
  have hpval : 0 < ℓ (ap - z) := by
    have heq : ℓ (yp - z) = rp * ℓ (ap - z) := by
      rw [hypEq, map_add, hSzero sp hsp, map_smul, smul_eq_mul, zero_add]
    apply not_le.mp
    intro hbad
    have hle := mul_nonpos_of_nonneg_of_nonpos hrp hbad
    rw [← heq] at hle
    exact (not_lt_of_ge hle) hyp.2
  have hnval : ℓ (an - z) < 0 := by
    have heq : ℓ (yn - z) = rn * ℓ (an - z) := by
      rw [hynEq, map_add, hSzero sn hsn, map_smul, smul_eq_mul, zero_add]
    apply not_le.mp
    intro hbad
    have hle := mul_nonneg hrn hbad
    rw [← heq] at hle
    exact (not_lt_of_ge hle) hyn.2
  have hpan : ap ≠ an := by
    intro heq
    rw [heq] at hpval
    exact (not_lt_of_ge hpval.le) hnval
  have hpair : {a | a ∉ edge ∧ insert a edge ∈ K.faces} = {ap, an} := by
    have hp : ap ∈ {a | a ∉ edge ∧ insert a edge ∈ K.faces} := ⟨hapNot, hapFace⟩
    have hn : an ∈ {a | a ∉ edge ∧ insert a edge ∈ K.faces} := ⟨hanNot, hanFace⟩
    rcases hcofaces with ⟨a, ha⟩ | ⟨a, b, hab, hpair⟩
    · exact (hpan ((show ap = a from ha.subset hp).trans
        (show an = a from ha.subset hn).symm)).elim
    · rcases hpair.subset hp with hpa | hpb <;>
        rcases hpair.subset hn with hna | hnb
      · exact (hpan (hpa.trans hna.symm)).elim
      · change ap = a at hpa
        change an = b at hnb
        rw [hpa, hnb]
        exact hpair
      · change ap = b at hpb
        change an = a at hna
        rw [hpb, hna]
        exact hpair.trans (pair_comm a b)
      · exact (hpan (hpb.trans hnb.symm)).elim
  refine ⟨ap - z, an - z, hpval, hnval, ?_⟩
  filter_upwards [hlocal] with y hy
  constructor
  · intro hyK
    obtain ⟨a, haNot, haFace, s, hs, r, hr, heq⟩ := hy.mp hyK
    have ha := hpair.subset ⟨haNot, haFace⟩
    rw [hS] at hs
    rcases ha with rfl | rfl
    · exact Or.inl (halfPlane_span.mp ⟨s, hs, r, hr, heq⟩)
    · exact Or.inr (halfPlane_span.mp ⟨s, hs, r, hr, heq⟩)
  · intro hyFold
    rcases hyFold with hyF | hyF
    · obtain ⟨s, hs, r, hr, heq⟩ := halfPlane_span.mpr hyF
      rw [← hS] at hs
      exact hy.mpr ⟨ap, hapNot, hapFace, s, hs, r, hr, heq⟩
    · obtain ⟨s, hs, r, hr, heq⟩ := halfPlane_span.mpr hyF
      rw [← hS] at hs
      exact hy.mpr ⟨an, hanNot, hanFace, s, hs, r, hr, heq⟩

/-- Every local datum is produced from the actual endpoint link object;
the caller supplies only a positive interior point of its ray. -/
theorem exists_actual_fold_on_inner_ray
    {K F : Geometry.SimplicialComplex ℝ E3} {Q : Set E3} {p : E3} {U : Set E3}
    (D : ActualDiskEndpointLinks.Data K F Q p U)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasFoldGerm (coneSet p D.newArc) (coneSet p D.seamArc)
      (p + t • (D.crossing - p)) := by
  letI : Finite D.link.faces := D.finite_link.to_subtype
  letI : Finite D.seamComplex.faces := D.finite_seamComplex.to_subtype
  letI : Finite D.leftComplex.faces := D.finite_leftComplex.to_subtype
  letI : Finite D.rightComplex.faces := D.finite_rightComplex.to_subtype
  let pF := D.cone.of_faces_subset D.seam_subcomplex
  let pX := D.cone.of_faces_subset D.left_subcomplex
  let pY := D.cone.of_faces_subset D.right_subcomplex
  let CF := coneComplex pF
  let CX := coneComplex pX
  let CY := coneComplex pY
  letI : Finite CF.faces := (coneComplex_faces_finite pF D.finite_seamComplex).to_subtype
  letI : Finite CX.faces := (coneComplex_faces_finite pX D.finite_leftComplex).to_subtype
  letI : Finite CY.faces := (coneComplex_faces_finite pY D.finite_rightComplex).to_subtype
  have hXsub : D.leftComplex.space ⊆ D.link.space := space_mono_of_faces_subset D.left_subcomplex
  have hYsub : D.rightComplex.space ⊆ D.link.space := space_mono_of_faces_subset D.right_subcomplex
  have hcNew : D.crossing ∈ D.newArc := (D.crossing_eq.symm.subset rfl).1
  have hcSeam : D.crossing ∈ D.seamArc := (D.crossing_eq.symm.subset rfl).2
  have hcF : D.crossing ∈ D.seamComplex.space := D.seam_space.symm.subset hcSeam
  have hmeet : D.link.space ∩ (D.leftComplex.space ∩ D.rightComplex.space) = D.seamArc := by
    rw [D.side_meet, inter_eq_right.mpr D.seam_subset]
  have hmidmeet : D.newArc ∩ D.seamArc = {D.newParameter (1 / 2)} := by
    rw [D.new_midpoint]
    exact D.crossing_eq
  have hlimits := ArcCrossingSides.closure_both_sides_of_once_crossing
    D.new_parameter D.new_subset (isPolyhedron_space D.leftComplex).isClosed
    (isPolyhedron_space D.rightComplex).isClosed D.side_cover.subset hmeet
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num) hmidmeet D.left_endpoint D.right_endpoint
  rw [D.new_midpoint] at hlimits
  have hleft := ArcCrossingSides.cone_side_closure D.cone.radial D.cone.notMem_space
    D.new_subset hXsub D.seam_subset hlimits.1 ht.1 ht.2.le
  have hright := ArcCrossingSides.cone_side_closure D.cone.radial D.cone.notMem_space
    D.new_subset hYsub D.seam_subset hlimits.2 ht.1 ht.2.le
  have hCcover : coneSet p D.link.space ⊆
      coneSet p D.leftComplex.space ∪ coneSet p D.rightComplex.space := by
    rw [D.side_cover, ConeRayPlane.cone_union]
  have hCmeet : coneSet p D.link.space ∩
      (coneSet p D.leftComplex.space ∩ coneSet p D.rightComplex.space) =
      coneSet p D.seamArc := by
    rw [ConeRayPlane.cone_inter_cone D.cone.radial hXsub hYsub, D.side_meet,
      inter_eq_right.mpr (coneSet_mono p D.seam_subset)]
  have hXclosed : IsClosed (coneSet p D.leftComplex.space) := by
    rw [← coneComplex_space_eq_coneSet pX]
    exact (isPolyhedron_space CX).isClosed
  have hYclosed : IsClosed (coneSet p D.rightComplex.space) := by
    rw [← coneComplex_space_eq_coneSet pY]
    exact (isPolyhedron_space CY).isClosed
  have hcBd : D.crossing ∉ (boundaryComplex 2 D.link).space := by
    rw [← D.disk_parameter.image_stdSimplexBoundary_eq_boundaryComplex D.link rfl]
    exact D.crossing_not_boundary
  have hCnb := ConeRayPlane.inner_ray_mem_nhds (by simp) D.cone
    (show IsPLBall 2 D.link.space from ⟨D.diskParameter, D.disk_parameter⟩)
    D.crossing_mem hcBd ht
  obtain ⟨ℓ, hℓ, haxis, hFplane⟩ := ConeRayPlane.exists_affine_seam_germ (by simp)
    pF D.seam_ball hcF D.crossing_not_vertex ht
  rw [D.seam_space] at hFplane
  let z := p + t • (D.crossing - p)
  let aheight : E3 →ᵃ[ℝ] ℝ := ℓ.toLinearMap.toAffineMap - AffineMap.const ℝ E3 (ℓ z)
  have haheight (w : E3) : aheight w = ℓ (w - z) := by
    change ℓ w - ℓ z = ℓ (w - z)
    exact (map_sub ℓ w z).symm
  have hFzero : ∀ᶠ w in 𝓝 z, w ∈ coneSet p D.seamArc ↔ aheight w = 0 := by
    filter_upwards [hFplane] with w hw
    change w ∈ coneSet p D.seamArc ↔ ℓ w - ℓ z = 0
    exact hw.trans sub_eq_zero.symm
  have hsign := ArcCrossingSides.height_limits_of_closed_separation hXclosed hYclosed
    hCcover hCmeet hCnb aheight hFzero hleft hright
  have hA : IsPLBall 1 D.newArc :=
    (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn D.new_parameter
  obtain ⟨R, hR, hRfin, hcR, -, hmarks⟩ :=
    FiniteMarkedBoundaryLinks.exists_actual_marked_star (ι := Unit) (fun _ => D.newArc)
      D.link (fun _ => hA.isPolyhedron) (fun _ => D.new_subset) D.crossing_mem
      isOpen_univ (mem_univ _)
  letI : Finite R.faces := hRfin.to_subtype
  let J := restrict R D.newArc
  have hJR : J.faces ⊆ R.faces := restrict_faces_subset R D.newArc
  letI : Finite J.faces := (hRfin.subset hJR).to_subtype
  have hJspace : J.space = D.newArc := hmarks ()
  have hJball : IsPLBall 1 J.space := hJspace.symm ▸ hA
  have hcJ : {D.crossing} ∈ J.faces := by
    refine ⟨hcR, ?_⟩
    simpa only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff] using hcNew
  let pJ := (D.cone.of_isSubdivision hR).of_faces_subset hJR
  let M := coneComplex pJ
  letI : Finite M.faces := (coneComplex_faces_finite pJ (Set.toFinite J.faces)).to_subtype
  have hM : IsCombinatorialManifoldWithBoundary 2 M :=
    (pJ.isPLBall_of_isPLBall hJball).isCombinatorialManifoldWithBoundary
  have hMspace : M.space = coneSet p D.newArc := by
    rw [coneComplex_space_eq_coneSet, hJspace]
  have hpc : p ≠ D.crossing := by
    intro heq
    exact D.cone.notMem_space
      (Eq.mpr (congrArg (fun w : E3 => w ∈ D.link.space) heq) D.crossing_mem)
  have hedge : ({p, D.crossing} : Finset E3) ∈ M.faces :=
    Or.inr (Or.inr ⟨{D.crossing}, hcJ, rfl⟩)
  have hzopen : z ∈ openSimplex ({p, D.crossing} : Finset E3) := by
    refine ⟨fun w => if w = p then 1 - t else t, ?_, ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwp | hwc
      · rw [hwp]
        simp only [if_pos (rfl : p = p), if_true]
        exact sub_pos.mpr ht.2
      · rw [hwc]
        simp only [if_neg (Ne.symm hpc)]
        exact ht.1
    · simp only [Finset.sum_pair hpc, if_pos (rfl : p = p),
        if_neg (Ne.symm hpc), if_true]
      ring
    · simp only [Finset.sum_pair hpc, if_pos (rfl : p = p),
        if_neg (Ne.symm hpc), if_true]
      dsimp only [z]
      module
  have hpos : z ∈ closure (M.space ∩ {w | 0 < ℓ (w - z)}) := by
    rw [hMspace]
    simpa only [haheight] using hsign.1
  have hneg : z ∈ closure (M.space ∩ {w | ℓ (w - z) < 0}) := by
    rw [hMspace]
    simpa only [haheight] using hsign.2
  obtain ⟨u, v, hu, hv, hfold⟩ := exists_fold_of_actual_edge_limits M hM hpc hedge
    hzopen ℓ haxis hpos hneg
  rw [hMspace] at hfold
  exact ⟨ℓ, D.crossing - p, u, v, sub_ne_zero.mpr hpc.symm, haxis, hu, hv, hfold, hFplane⟩

end RauzyN4.ActualConeArcFold

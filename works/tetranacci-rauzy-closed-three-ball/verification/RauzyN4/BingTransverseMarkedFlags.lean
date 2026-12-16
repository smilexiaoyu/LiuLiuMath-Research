import DifferentialGeometry.Topology.PiecewiseLinear.AmbientPointMove
import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed
import RauzyN4.PinnedLoopCompatible
import DifferentialGeometry.Topology.PiecewiseLinear.DiskMapHalfspaceExtension
import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskStraightening
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexHalfspaceCoordinates
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphOpen
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Separation.Connected

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingTransverseMarkedFlags

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000

/- Adapted from DifferentialGeometry's SphericalDiskChart, SphericalDiskPlaneChart,
DiskMapHalfspaceScaling and ChartDiskMove (copyright 2026 DifferentialGeometry
contributors, Apache-2.0). The relative coordinate restriction and conjugation
lemmas are supplied by the existing PinnedLoopCompatible kernel declarations. -/
private theorem solid_boundary_chart {Y D O : Set E}
    (hY : IsPLBall 3 Y) (hD : IsPLBall 2 D) (hDY : D ⊆ frontier Y)
    (hO : IsOpen O) (hDO : D ⊆ O) :
    ∃ e : OpenPartialHomeomorph E (ℝ × ℝ × ℝ),
      D ⊆ e.source ∧ e.source ⊆ O ∧
      IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target ∧
      (∀ x ∈ e.source, x ∈ frontier Y ↔ (e x).2.2 = 0) ∧
      (∀ x ∈ e.source, x ∈ Y ↔ 0 ≤ (e x).2.2) := by
  classical
  have hS := hY.isPLSphere_frontier
  obtain ⟨z, hz, hzD⟩ := (hS.isConnected_sdiff_of_isPLBall_two hD hDY).nonempty
  obtain ⟨K, hKfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK := (hKS.symm ▸ hS).isCombinatorialManifold (K := K)
  obtain ⟨Q, hQ, hsub, _⟩ := hK.exists_isPLBall_subset_of_mem_nhds
    (hKS.symm ▸ hz) (hD.isPolyhedron.isClosed.isOpen_compl.mem_nhds hzD)
  rw [hKS] at hsub
  let D' := closure (frontier Y \ Q)
  have hD' : IsPLBall 2 D' := hS.isPLBall_closure_sdiff hQ (hsub.trans inter_subset_left)
  have hD'Y : D' ⊆ frontier Y := closure_minimal sdiff_subset isClosed_frontier
  have hrest : frontier Y \ D' ⊆ Q := by
    intro y hy
    by_contra hn
    exact hy.2 (subset_closure ⟨hy.1, hn⟩)
  have havoid : ∀ x ∈ D, x ∉ closure (frontier Y \ D') :=
    fun x hx h => (hsub (closure_minimal hrest hQ.isPolyhedron.isClosed h)).2 hx
  obtain ⟨T, a, f, hT, hcard, ha, hf, hfY, hfD'⟩ :=
    hY.exists_ambient_isPLHomeomorphOn_disk_to_simplex hD' hD'Y
  have hspan : affineSpan ℝ (range ((↑) : T → E)) = ⊤ :=
    hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      simpa only [Fintype.card_coe, finrank_euclideanSpace, Fintype.card_fin] using hcard)
  let b : AffineBasis T ℝ E := ⟨(↑), hT, hspan⟩
  let aT : T := ⟨a, ha⟩
  have hbr : range b = (T : Set E) := Subtype.range_coe
  have hnonneg (x : E) :
      x ∈ convexHull ℝ (T : Set E) ↔ ∀ i, 0 ≤ b.coord i x := by
    rw [← hbr, b.convexHull_eq_nonneg_coord]
    rfl
  have hface (v : T) (x : E) :
      x ∈ convexHull ℝ (T.erase v.1 : Set E) ↔
        (∀ i, 0 ≤ b.coord i x) ∧ b.coord v x = 0 := by
    have himage : b '' ((Finset.univ.erase v : Finset T) : Set T) =
        (T.erase v.1 : Set E) := by
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h), i.2⟩
      · intro hy
        refine ⟨⟨y, (Finset.mem_erase.mp hy).2⟩, ?_, rfl⟩
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
    rw [← himage, mem_convexHull_image_affineBasis_iff]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not, forall_eq]
  have hfcl : f '' closure (frontier Y \ D') =
      closure (frontier (convexHull ℝ (T : Set E)) \ convexHull ℝ (T.erase a : Set E)) := by
    rw [f.image_closure, image_sdiff f.injective, f.image_frontier, hfY, hfD']
  have hposD : ∀ x ∈ D, ∀ i : T, i ≠ aT → 0 < b.coord i (f x) := by
    intro x hx i hia
    have hfx : f x ∈ convexHull ℝ (T : Set E) := by
      rw [← hfY]
      exact mem_image_of_mem f (hY.isPolyhedron.isClosed.frontier_subset (hDY hx))
    have hn := (hnonneg (f x)).mp hfx
    by_contra hi
    have hzero : b.coord i (f x) = 0 := le_antisymm (not_lt.mp hi) (hn i)
    have hcl : f x ∈
        closure (frontier (convexHull ℝ (T : Set E)) \
          convexHull ℝ (T.erase a : Set E)) := by
      rw [closure_frontier_convexHull_sdiff_convexHull_erase T hT
        (by rw [← hbr]; exact hspan) ha,
        simplexAvoiding_singleton_space]
      exact mem_iUnion₂.mpr ⟨i.1,
        Finset.mem_erase.mpr ⟨fun h => hia (Subtype.ext h), i.2⟩,
        (hface i (f x)).mpr ⟨hn, hzero⟩⟩
    obtain ⟨y, hy, heq⟩ := hfcl.symm ▸ hcl
    exact havoid x hx (f.injective heq ▸ hy)
  obtain ⟨g, hg⟩ := exists_affineEquiv_prod_coord_of_affineBasis b
    (by simpa only [Fintype.card_coe] using hcard) aT
  let F : E ≃ₜ (ℝ × ℝ × ℝ) := f.trans g.toContinuousAffineEquiv.toHomeomorph
  have hgPL : IsPLHomeomorphOn g univ univ := by
    refine ⟨bijOn_univ.mpr g.bijective,
      isPiecewiseAffineOn_of_affine g.toAffineMap isOpen_univ, ?_⟩
    refine (isPiecewiseAffineOn_of_affine g.symm.toAffineMap isOpen_univ).congr ?_
    intro y _
    change Function.invFunOn (⇑g) univ y = g.symm y
    apply g.injective
    simpa only [g.apply_symm_apply] using
      (bijOn_univ.mpr g.bijective).invOn_invFunOn.2 (mem_univ y)
  have hF : IsPLHomeomorphOn F univ univ := hf.trans hgPL
  let V : Set E := {x | ∀ i : T, i ≠ aT → 0 < b.coord i x}
  have hV : IsOpen V := by
    simp only [V, ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_lt continuous_const (b.coord i).continuous_of_finiteDimensional
  let U : Set E := O ∩ f ⁻¹' V
  have hU : IsOpen U := hO.inter (hV.preimage f.continuous)
  have hDU : D ⊆ U := fun x hx => ⟨hDO hx, hposD x hx⟩
  have hFU : IsOpen (F '' U) := F.isOpenMap U hU
  have hFUpl := hF.restrict_isOpen hU (subset_univ U) hFU
  let e := hFUpl.toOpenPartialHomeomorph hU hFU
  have hYcoord : ∀ x ∈ U, x ∈ Y ↔ 0 ≤ (F x).2.2 := by
    intro x hx
    change x ∈ Y ↔ 0 ≤ (g (f x)).2.2
    rw [hg]
    have hmem : x ∈ Y ↔ f x ∈ convexHull ℝ (T : Set E) := by
      rw [← hfY, f.injective.mem_set_image]
    rw [hmem, hnonneg]
    constructor
    · exact fun h => h aT
    · intro h i
      by_cases hi : i = aT
      · simpa only [hi] using h
      · exact (hx.2 i hi).le
  have hYimage : e.IsImage Y {z | 0 ≤ z.2.2} := by
    intro x hx
    exact (hYcoord x hx).symm
  have hfront : frontier {z : ℝ × ℝ × ℝ | 0 ≤ z.2.2} = {z | z.2.2 = 0} := by
    change frontier ((Prod.snd ∘ (Prod.snd : ℝ × ℝ × ℝ → ℝ × ℝ)) ⁻¹' Ici 0) = _
    rw [← (isOpenMap_snd.comp isOpenMap_snd).preimage_frontier_eq_frontier_preimage
      (continuous_snd.comp continuous_snd), frontier_Ici]
    rfl
  refine ⟨e, hDU, inter_subset_left, hFUpl.isPiecewiseAffineOn,
    hFUpl.isPiecewiseAffineOn_invFunOn, ?_, hYcoord⟩
  intro x hx
  have hb := hYimage.frontier hx
  rw [hfront] at hb
  exact hb.symm

private theorem solid_boundary_plane_chart {Y D O : Set E}
    (hY : IsPLBall 3 Y) (hD : IsPLBall 2 D) (hDY : D ⊆ frontier Y)
    (hO : IsOpen O) (hDO : D ⊆ O) :
    ∃ e : OpenPartialHomeomorph E (Plane × ℝ),
      D ⊆ e.source ∧ e.source ⊆ O ∧
      IsPiecewiseAffineOn e e.source ∧ IsPiecewiseAffineOn e.symm e.target ∧
      (∀ x ∈ e.source, x ∈ frontier Y ↔ (e x).2 = 0) ∧
      (∀ x ∈ e.source, x ∈ Y ↔ 0 ≤ (e x).2) := by
  obtain ⟨e, hDe, heO, he, hei, heS, heY⟩ :=
    solid_boundary_chart hY hD hDY hO hDO
  let g : (ℝ × ℝ) ≃ₗ[ℝ] Plane :=
    (LinearEquiv.finTwoArrow ℝ ℝ).symm.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  let L : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Plane × ℝ) :=
    (LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.trans
      (g.prodCongr (LinearEquiv.refl ℝ ℝ))
  let l := L.toContinuousLinearEquiv.toHomeomorph.toOpenPartialHomeomorph
  let k := e.trans l
  have hks : k.source = e.source := by
    ext x
    simp only [k, OpenPartialHomeomorph.trans_source, l,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
  have hki : IsPiecewiseAffineOn k.symm k.target := by
    have hli : IsPiecewiseAffineOn l.symm l.target :=
      isPiecewiseAffineOn_of_affine L.symm.toLinearMap.toAffineMap isOpen_univ
    exact hei.comp hli
  refine ⟨k, hks ▸ hDe, hks ▸ heO, ?_, hki, ?_, ?_⟩
  · have hl : IsPiecewiseAffineOn l l.source :=
      isPiecewiseAffineOn_of_affine L.toLinearMap.toAffineMap isOpen_univ
    exact hl.comp he
  · intro x hx
    exact heS x (hks ▸ hx)
  · intro x hx
    exact heY x (hks ▸ hx)

private theorem scaled_disk_move {P : Set Plane} (hP : IsPLBall 2 P)
    {u : Plane → Plane} (hu : IsPLHomeomorphOn u P P) (hfix : EqOn u id (frontier P))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : (Plane × ℝ) ≃ₜ (Plane × ℝ), IsPLHomeomorphOn f univ univ ∧
      (∀ x ∈ P, f (x, 0) = (u x, 0)) ∧ EqOn f id (P ×ˢ Icc (-δ) δ)ᶜ ∧
      ∀ z, 0 ≤ (f z).2 ↔ 0 ≤ z.2 := by
  obtain ⟨f, hf, hf0, hffix, hfside, _⟩ :=
    exists_isPLHomeomorphOn_extension_halfspaces hP hu hfix
  let A : (Plane × ℝ) ≃ₗ[ℝ] (Plane × ℝ) :=
    (LinearEquiv.refl ℝ Plane).prodCongr (LinearEquiv.smulOfNeZero ℝ ℝ δ hδ.ne')
  let R := A.toContinuousLinearEquiv.toHomeomorph
  have hRapp : ∀ z, R z = (z.1, δ * z.2) := fun _ => rfl
  have hR0 : ∀ x, R (x, 0) = (x, 0) := fun x => by rw [hRapp, mul_zero]
  have hRi0 : ∀ x, R.symm (x, 0) = (x, 0) := fun x => by
    apply R.injective
    rw [R.apply_symm_apply, hR0]
  have hRpl : IsPLHomeomorphOn R univ univ :=
    isPLHomeomorphOn_univ_of_affineEquiv A.toAffineEquiv
  have hRbox : ∀ z, R z ∈ P ×ˢ Icc (-δ) δ ↔ z ∈ P ×ˢ Icc (-1 : ℝ) 1 := by
    intro z
    change (z.1 ∈ P ∧ -δ ≤ δ * z.2 ∧ δ * z.2 ≤ δ) ↔
      z.1 ∈ P ∧ (-1 : ℝ) ≤ z.2 ∧ z.2 ≤ 1
    have hlo : -δ ≤ δ * z.2 ↔ (-1 : ℝ) ≤ z.2 := by
      simpa only [mul_neg_one] using (mul_le_mul_iff_right₀ hδ (b := -1) (c := z.2))
    have hhi : δ * z.2 ≤ δ ↔ z.2 ≤ 1 := by
      simpa only [mul_one] using (mul_le_mul_iff_right₀ hδ (b := z.2) (c := 1))
    rw [hlo, hhi]
  have hRibox : ∀ z, R.symm z ∈ P ×ˢ Icc (-1 : ℝ) 1 ↔ z ∈ P ×ˢ Icc (-δ) δ := by
    intro z
    rw [← hRbox, R.apply_symm_apply]
  have hRside : ∀ z, 0 ≤ (R z).2 ↔ 0 ≤ z.2 := fun z =>
    mul_nonneg_iff_of_pos_left hδ
  have hRiside : ∀ z, 0 ≤ (R.symm z).2 ↔ 0 ≤ z.2 := fun z => by
    rw [← hRside, R.apply_symm_apply]
  refine ⟨(R.symm.trans f).trans R, (hRpl.homeomorph_symm.trans hf).trans hRpl, ?_, ?_, ?_⟩
  · intro x hx
    change R (f (R.symm (x, 0))) = (u x, 0)
    rw [hRi0, hf0 x hx, hR0]
  · intro z hz
    change R (f (R.symm z)) = z
    rw [hffix (mt (hRibox z).mp hz), id_eq, R.apply_symm_apply]
  · intro z
    exact (hRside _).trans ((hfside _).trans (hRiside z))

private theorem supported_chart_move
    (e : OpenPartialHomeomorph E (Plane × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    {P : Set Plane} (hP : IsPLBall 2 P) (hPt : P ×ˢ {0} ⊆ e.target)
    {u : Plane → Plane} (hu : IsPLHomeomorphOn u P P) (huf : EqOn u id (frontier P))
    {Y : Set E} (hY : ∀ x ∈ e.source, x ∈ Y ↔ 0 ≤ (e x).2) :
    ∃ δ : ℝ, 0 < δ ∧ P ×ˢ Icc (-δ) δ ⊆ e.target ∧
      ∃ Φ : E ≃ₜ E, IsPLHomeomorphOn Φ univ univ ∧
        EqOn Φ id (e.symm '' (P ×ˢ Icc (-δ) δ))ᶜ ∧
        (∀ x ∈ P, Φ (e.symm (x, 0)) = e.symm (u x, 0)) ∧
        ∀ x, Φ x ∈ Y ↔ x ∈ Y := by
  obtain ⟨W, V, _, hV, hPW, h0V, hWV⟩ :=
    generalized_tube_lemma hP.isPolyhedron.isCompact isCompact_singleton e.open_target hPt
  obtain ⟨δ, hδ, hδV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h0V (mem_singleton 0)))
  have hbox : P ×ˢ Icc (-δ) δ ⊆ e.target := by
    apply (prod_mono hPW ?_).trans hWV
    simpa only [Real.closedBall_eq_Icc, zero_sub, zero_add] using hδV
  obtain ⟨f, hf, hf0, hfix, hside⟩ := scaled_disk_move hP hu huf hδ
  have hcompact : IsCompact (P ×ˢ Icc (-δ) δ) := hP.isPolyhedron.isCompact.prod isCompact_Icc
  have hft : MapsTo f e.target e.target := by
    intro z hz
    by_contra hn
    have heq : f z = z := f.injective (hfix (fun h => hn (hbox h)))
    exact hn (heq.symm ▸ hz)
  let Φ := e.conjugateHomeomorph f hcompact hbox hfix
  have hΦ : IsPLHomeomorphOn Φ univ univ := by
    apply isPLHomeomorphOn_openPartialHomeomorph Φ.toOpenPartialHomeomorph
    exact isPiecewiseAffineOn_conjugateMap e he hei
      (hf.isPiecewiseAffineOn.mono e.open_target (subset_univ _)) hft hcompact hbox hfix
  refine ⟨δ, hδ, hbox, Φ, hΦ, e.conjugateMap_eqOn_compl hfix, ?_, ?_⟩
  · intro x hx
    change e.conjugateMap f (e.symm (x, 0)) = _
    have ht := hPt (show (x, (0 : ℝ)) ∈ P ×ˢ {0} from ⟨hx, rfl⟩)
    rw [e.conjugateMap_of_mem _ (e.map_target ht), e.right_inv ht, hf0 x hx]
  · exact fun x => e.conjugateMap_mem_iff (B := {z : Plane × ℝ | 0 ≤ z.2})
      hft hY (fun z _ => hside z) x

private theorem image_of_fixed_complement (f : E ≃ₜ E) {V : Set E}
    (fixed : EqOn f id Vᶜ) : f '' V = V := by
  have hc : f '' Vᶜ = Vᶜ := fixed.image_eq.trans (image_id _)
  have h := f.image_compl Vᶜ
  simpa only [compl_compl, hc] using h

private theorem disk_around_pair {S : Set E} (hS : IsPLSphere 2 S) {p q : E}
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ S ∧
      p ∈ D \ r '' stdSimplexBoundary 2 ∧ q ∈ D \ r '' stdSimplexBoundary 2 := by
  classical
  let F : Set E := {p, q}
  have hF : F.Finite := (finite_singleton q).insert p
  obtain ⟨z, hz, hzF⟩ := (hS.isConnected.isPreconnected.infinite_of_nontrivial
    ⟨p, hp, q, hq, hne⟩).exists_notMem_finite hF
  obtain ⟨K, hKfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK := (hKS.symm ▸ hS).isCombinatorialManifold (K := K)
  obtain ⟨Q, hQ, hsub, _⟩ := hK.exists_isPLBall_subset_of_mem_nhds
    (hKS.symm ▸ hz) (hF.isClosed.isOpen_compl.mem_nhds hzF)
  rw [hKS] at hsub
  have hQS := hsub.trans inter_subset_left
  let D := closure (S \ Q)
  obtain ⟨r, hr⟩ : IsPLBall 2 D := hS.isPLBall_closure_sdiff hQ hQS
  have rim : r '' stdSimplexBoundary 2 ⊆ Q :=
    (hS.image_stdSimplexBoundary_complement hQ hQS hr).subset.trans inter_subset_right
  have mark {x : E} (hx : x ∈ S) (hxF : x ∈ F) : x ∈ D \ r '' stdSimplexBoundary 2 := by
    have hxQ : x ∉ Q := fun h => (hsub h).2 hxF
    exact ⟨subset_closure ⟨hx, hxQ⟩, fun h => hxQ (rim h)⟩
  exact ⟨D, r, hr, closure_minimal sdiff_subset hS.isPolyhedron.isClosed,
    mark hp (by simp [F]), mark hq (by simp [F])⟩

/-- Move one prescribed frontier point to another, within any prescribed
neighborhood of the frontier and preserving the solid ball. -/
theorem move_frontier_mark {B O : Set E} (hB : IsPLBall 3 B)
    (hO : IsOpen O) (hBO : frontier B ⊆ O) {x p : E}
    (hx : x ∈ frontier B) (hp : p ∈ frontier B) :
    ∃ f : E ≃ₜ E, IsPLHomeomorphOn f univ univ ∧ EqOn f id Oᶜ ∧
      f '' B = B ∧ f x = p := by
  classical
  by_cases same : x = p
  · refine ⟨Homeomorph.refl E, ?_, fun _ _ => rfl, image_id _, same⟩
    exact ⟨bijOn_id univ, isPiecewiseAffineOn_id isOpen_univ,
      (isPiecewiseAffineOn_id isOpen_univ).congr
        (fun _ hy => (bijOn_id univ).invOn_invFunOn.1 hy)⟩
  obtain ⟨D, r, hr, hDS, hxD, hpD⟩ := disk_around_pair hB.isPLSphere_frontier hx hp same
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  obtain ⟨e, hDe, heO, he, hei, heS, heB⟩ :=
    solid_boundary_plane_chart hB hD hDS hO (hDS.trans hBO)
  let π : E → Plane := fun y => (e y).1
  let P := π '' D
  have hπa : IsPiecewiseAffineOn π D := by
    have ha := (isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ Plane ℝ).toAffineMap
      isOpen_univ).comp (he.mono_of_isPolyhedron hD.isPolyhedron hDe)
    rw [preimage_univ, inter_univ] at ha
    exact ha.congr fun _ _ => rfl
  have ez {y : E} (hy : y ∈ D) : e y = (π y, 0) :=
    Prod.ext rfl ((heS y (hDe hy)).mp (hDS hy))
  have hπinj : InjOn π D := by
    intro y hy z hz h
    apply e.injOn (hDe hy) (hDe hz)
    rw [ez hy, ez hz, h]
  have hπ : IsPLHomeomorphOn π D P :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hD.isPolyhedron hπa hπinj.bijOn_image
  have hP : IsPLBall 2 P := hD.of_isPLHomeomorphOn hπ
  have hπrim : π '' (r '' stdSimplexBoundary 2) = frontier P := by
    rw [image_image]
    exact (hr.trans hπ).image_stdSimplexBoundary
  have rimD : r '' stdSimplexBoundary 2 ⊆ D :=
    (image_mono (fun _ hs => hs.1)).trans hr.image_eq.subset
  have intP {y : E} (hy : y ∈ D \ r '' stdSimplexBoundary 2) : π y ∈ interior P := by
    apply (mem_interior_iff_notMem_frontier (hπ.bijOn.mapsTo hy.1)).mpr
    intro h
    obtain ⟨z, hz, heq⟩ := hπrim.symm.subset h
    exact hy.2 ((hπinj (rimD hz) hy.1 heq) ▸ hz)
  obtain ⟨u, hu, ufix, umark⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl
    isOpen_interior (hP.isConnected_interior_of_finrank (by simp)).isPreconnected
    (intP hxD) (intP hpD)
  have uint : u '' interior P = interior P := by
    have hc := ufix.image_eq.trans (image_id _)
    have h := u.image_compl (interior P)ᶜ
    simpa only [compl_compl, hc] using h
  have uP : u '' P = P := by
    rw [← hP.closure_interior, u.image_closure, uint]
  have ur : IsPLHomeomorphOn u P P := by
    have h := hu.restrict hP.isPolyhedron (subset_univ P)
    rwa [uP] at h
  have ht : P ×ˢ ({0} : Set ℝ) ⊆ e.target := by
    rintro ⟨a, b⟩ ⟨⟨y, hy, rfl⟩, hb⟩
    have hb' : b = 0 := hb
    rw [hb', ← ez hy]
    exact e.map_source (hDe hy)
  obtain ⟨δ, _, hbox, f, hf, hfix, hact, hside⟩ :=
    supported_chart_move e he hei hP ht ur (fun _ hy => ufix hy.2) heB
  have val {y : E} (hy : y ∈ D) : e.symm (π y, 0) = y := by
    rw [← ez hy, e.left_inv (hDe hy)]
  refine ⟨f, hf, hfix.mono (compl_subset_compl.mpr ?_), ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact heO (e.map_target (hbox hv))
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hside y).mpr hy
    · intro hz
      refine ⟨f.symm z, (hside _).mp ?_, f.apply_symm_apply _⟩
      rwa [f.apply_symm_apply]
  · calc
      f x = f (e.symm (π x, 0)) := congrArg f (val hxD.1).symm
      _ = e.symm (u (π x), 0) := hact _ (hπ.bijOn.mapsTo hxD.1)
      _ = e.symm (π p, 0) := by rw [umark]
      _ = p := val hpD.1

/-- Simultaneously place the two actual marks on prescribed points of
their respective frontiers. The two moves have disjoint neighborhoods. -/
theorem nested_marks {B₀ B₁ O : Set E} (h₀ : IsPLBall 3 B₀) (h₁ : IsPLBall 3 B₁)
    (nest : B₀ ⊆ interior B₁) (hO : IsOpen O) (inside : frontier B₀ ∪ frontier B₁ ⊆ O)
    {x₀ x₁ p₀ p₁ : E} (hx₀ : x₀ ∈ frontier B₀) (hx₁ : x₁ ∈ frontier B₁)
    (hp₀ : p₀ ∈ frontier B₀) (hp₁ : p₁ ∈ frontier B₁) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧ EqOn h id Oᶜ ∧
      h '' B₀ = B₀ ∧ h '' B₁ = B₁ ∧ h x₀ = p₀ ∧ h x₁ = p₁ := by
  have hB₀ := h₀.isPolyhedron.isClosed
  have hdis : Disjoint (frontier B₀) (frontier B₁) :=
    disjoint_left.mpr fun _ hz hm => hm.2 (nest (hB₀.frontier_subset hz))
  obtain ⟨U, V, hU, hV, h₀U, h₁V, hUV⟩ := normal_separation isClosed_frontier isClosed_frontier hdis
  let I := (O ∩ U) ∩ interior B₁
  let J := (O ∩ V) ∩ B₀ᶜ
  have FI : frontier B₀ ⊆ I := fun _ hz =>
    ⟨⟨inside (Or.inl hz), h₀U hz⟩, nest (hB₀.frontier_subset hz)⟩
  have FJ : frontier B₁ ⊆ J := fun _ hz =>
    ⟨⟨inside (Or.inr hz), h₁V hz⟩, fun hm => hz.2 (nest hm)⟩
  obtain ⟨f, hf, fixf, bf, fx⟩ := move_frontier_mark h₀
    ((hO.inter hU).inter isOpen_interior) FI hx₀ hp₀
  obtain ⟨g, hg, fixg, bg, gx⟩ := move_frontier_mark h₁
    ((hO.inter hV).inter hB₀.isOpen_compl) FJ hx₁ hp₁
  have g₀ : EqOn g id B₀ := fun z hz => fixg (fun hj : z ∈ J => hj.2 hz)
  have f₁ : EqOn f id B₁ᶜ :=
    fun z hz => fixf (fun hi : z ∈ I => hz (interior_subset hi.2))
  have f₁fr : EqOn f id (frontier B₁) :=
    fun z hz => fixf (fun hi : z ∈ I => disjoint_left.mp hUV hi.1.2 (h₁V hz))
  refine ⟨f.trans g, hf.trans hg, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (congrArg g (fixf (fun hi : z ∈ I => hz hi.1.1))).trans
      (fixg (fun hj : z ∈ J => hz hj.1.1))
  · change (g ∘ f) '' B₀ = _
    rw [image_comp, bf]
    exact g₀.image_eq.trans (image_id _)
  · change (g ∘ f) '' B₁ = _
    rw [image_comp, image_of_fixed_complement f f₁, bg]
  · exact (congrArg g fx).trans (g₀ (hB₀.frontier_subset hp₀))
  · exact (congrArg g (f₁fr hx₁)).trans gx

end RauzyN4.BingTransverseMarkedFlags

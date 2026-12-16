import RauzyN4.WalledArcDiskMarking
import RauzyN4.SurfaceStripEndMatching

/-!
The two horizontal faces of the actual marked disk determine compatible
actual rectangle strips.  The late strip is uniformly narrowed.  Its
two actual boundary arcs are pulled through the original top wall map,
and the early strip is internally reparameterized to those exact end
images.  These data make the removed wall strips literal old-wall
products, rather than arbitrary varying neighborhoods of the fibers.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism
open RauzyN4.SurfaceStripEndMatching

namespace RauzyN4.WalledDiskBoundaryStrips

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

local instance : DecidableEq E3 := Classical.decEq _

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J

structure Data {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
    {B : WalledArcBoundary.Data D A γ} (Q : WalledArcDiskMarking.Data D B) where
  earlyRegion : Set E3
  lateRegion : Set E3
  early : ℝ × ℝ → E3
  late : ℝ × ℝ → E3
  early_product : IsPLHomeomorphOn early Rect earlyRegion
  late_product : IsPLHomeomorphOn late Rect lateRegion
  early_subset : earlyRegion ⊆ D.early.space
  late_subset : lateRegion ⊆ D.late.space
  early_center : ∀ t ∈ I, early (t, 0) = Q.earlyArc t
  late_center : ∀ t ∈ I, late (t, 0) = γ t
  early_proper : ∀ p ∈ Rect,
    early p ∈ (boundaryComplex 2 D.early).space ↔ p.1 = 0 ∨ p.1 = 1
  late_proper : ∀ p ∈ Rect,
    late p ∈ (boundaryComplex 2 D.late).space ↔ p.1 = 0 ∨ p.1 = 1
  end0 : ℝ → E3
  end1 : ℝ → E3
  end0_product : IsPLHomeomorphOn end0 J (endImage early 0)
  end1_product : IsPLHomeomorphOn end1 J (endImage early 1)
  end0_zero : end0 0 = B.a
  end1_zero : end1 0 = B.b
  end0_top : ∀ s ∈ J, D.wall (end0 s, 1) = late (0, s)
  end1_top : ∀ s ∈ J, D.wall (end1 s, 1) = late (1, s)

namespace Data

variable {D : WalledSurfaceCobordism.Data} {A : Set E3} {γ : ℝ → E3}
  {B : WalledArcBoundary.Data D A γ} {Q : WalledArcDiskMarking.Data D B}
  (S : Data Q)

theorem end0_boundary {s : ℝ} (hs : s ∈ J) :
    S.end0 s ∈ (boundaryComplex 2 D.early).space := by
  obtain ⟨u, hu, hue⟩ := S.end0_product.bijOn.mapsTo hs
  exact hue ▸ (S.early_proper (0, u) ⟨by norm_num, hu⟩).mpr (Or.inl rfl)

theorem end1_boundary {s : ℝ} (hs : s ∈ J) :
    S.end1 s ∈ (boundaryComplex 2 D.early).space := by
  obtain ⟨u, hu, hue⟩ := S.end1_product.bijOn.mapsTo hs
  exact hue ▸ (S.early_proper (1, u) ⟨by norm_num, hu⟩).mpr (Or.inr rfl)

theorem end_disjoint : Disjoint (endImage S.early 0) (endImage S.early 1) := by
  apply disjoint_left.mpr
  rintro x ⟨s, hs, hse⟩ ⟨t, ht, hte⟩
  have he := S.early_product.bijOn.injOn ⟨by norm_num, hs⟩ ⟨by norm_num, ht⟩
    (hse.trans hte.symm)
  have hh := congrArg Prod.fst he
  norm_num at hh

end Data

/-- The endpoint inverses, both relative neighborhoods, the common
positive width and the actual replacement early strip are all internal. -/
theorem exists_actual_matching_strips
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) (Q : WalledArcDiskMarking.Data D B)
    (hγ : IsPLHomeomorphOn γ I A) (hAL : A ⊆ D.late.space)
    (hproper : A ∩ (boundaryComplex 2 D.late).space = {γ 0, γ 1}) :
    Nonempty (Data Q) := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite D.late.faces := D.finite_late.to_subtype
  letI : Finite (boundaryComplex 2 D.early).faces :=
    (boundaryComplex_faces_finite 2 D.early).to_subtype
  letI : Finite (boundaryComplex 2 D.late).faces :=
    (boundaryComplex_faces_finite 2 D.late).to_subtype
  have h0 : (0 : ℝ) ∈ I := by norm_num
  have h1 : (1 : ℝ) ∈ I := by norm_num
  have hz : (0 : ℝ) ∈ J := by norm_num
  have hαproper : Q.earlyArc '' I ∩ (boundaryComplex 2 D.early).space =
      {Q.earlyArc 0, Q.earlyArc 1} := by
    rw [Q.early_zero, Q.early_one]
    exact Q.early_boundary
  obtain ⟨WE, E, hE, hEE, hEcore, hEproper, hEnhds⟩ :=
    SurfaceProperArcStripBasic.exists_actual_strip D.early D.early_manifold
      Q.early_embedding Q.early_subset hαproper
  obtain ⟨WL, L, hL, hLL, hLcore, hLproper, -⟩ :=
    SurfaceProperArcStripBasic.exists_actual_strip D.late D.late_manifold hγ hAL hproper
  let φ : E3 → E3 := fun x => D.wall (x, 1)
  let φi : E3 → E3 := Function.invFunOn φ (boundaryComplex 2 D.early).space
  have hφ : IsPLHomeomorphOn φ (boundaryComplex 2 D.early).space
      (boundaryComplex 2 D.late).space := D.top_wall_parameter
  have hφi : IsPLHomeomorphOn φi (boundaryComplex 2 D.late).space
      (boundaryComplex 2 D.early).space := hφ.symm
  have hEndL (a : ℝ) (ha : a = 0 ∨ a = 1) :
      endImage L a ⊆ (boundaryComplex 2 D.late).space := by
    have haI : a ∈ I := by rcases ha with rfl | rfl <;> norm_num
    rintro y ⟨s, hs, rfl⟩
    exact (hLproper (a, s) ⟨haI, hs⟩).mpr ha
  let c₀ : ℝ → E3 := φi ∘ fun s => L (0, s)
  let c₁ : ℝ → E3 := φi ∘ fun s => L (1, s)
  have hc₀' := (end_product hL h0).trans
    (hφi.restrict ((isPLBall_Icc (by norm_num : (-1 : ℝ) < 1)).of_isPLHomeomorphOn
      (end_product hL h0)).isPolyhedron (hEndL 0 (Or.inl rfl)))
  have hc₁' := (end_product hL h1).trans
    (hφi.restrict ((isPLBall_Icc (by norm_num : (-1 : ℝ) < 1)).of_isPLHomeomorphOn
      (end_product hL h1)).isPolyhedron (hEndL 1 (Or.inr rfl)))
  have hc₀ : IsPLHomeomorphOn c₀ J (c₀ '' J) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      hc₀'.isPiecewiseAffineOn hc₀'.bijOn.injOn.bijOn_image
  have hc₁ : IsPLHomeomorphOn c₁ J (c₁ '' J) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      hc₁'.isPiecewiseAffineOn hc₁'.bijOn.injOn.bijOn_image
  have hc₀B : MapsTo c₀ J (boundaryComplex 2 D.early).space := fun s hs =>
    hφi.bijOn.mapsTo ((hLproper (0, s) ⟨h0, hs⟩).mpr (Or.inl rfl))
  have hc₁B : MapsTo c₁ J (boundaryComplex 2 D.early).space := fun s hs =>
    hφi.bijOn.mapsTo ((hLproper (1, s) ⟨h1, hs⟩).mpr (Or.inr rfl))
  have hc₀0 : c₀ 0 = B.a := by
    change Function.invFunOn φ (boundaryComplex 2 D.early).space (L (0, 0)) = B.a
    rw [hLcore 0 h0, ← B.a_top]
    exact hφ.bijOn.invOn_invFunOn.1 B.a_boundary
  have hc₁0 : c₁ 0 = B.b := by
    change Function.invFunOn φ (boundaryComplex 2 D.early).space (L (1, 0)) = B.b
    rw [hLcore 1 h1, ← B.b_top]
    exact hφ.bijOn.invOn_invFunOn.1 B.b_boundary
  have hE0 : E (0, 0) = B.a := (hEcore 0 h0).trans Q.early_zero
  have hE1 : E (1, 0) = B.b := (hEcore 1 h1).trans Q.early_one
  have hWE0 : WE ∈ 𝓝[D.early.space] (E (0, 0)) := by
    rw [hEcore 0 h0]
    exact hEnhds (Q.earlyArc 0) (mem_image_of_mem _ h0)
  have hWE1 : WE ∈ 𝓝[D.early.space] (E (1, 0)) := by
    rw [hEcore 1 h1]
    exact hEnhds (Q.earlyArc 1) (mem_image_of_mem _ h1)
  have hU₀ := open_end_mem_nhdsWithin hE (boundaryComplex_space_subset 2 D.early)
    h0 h1 (by norm_num : (0 : ℝ) ≠ 1) hEproper hWE0
  have hU₁ := open_end_mem_nhdsWithin hE (boundaryComplex_space_subset 2 D.early)
    h1 h0 (by norm_num : (1 : ℝ) ≠ 0)
    (fun p hp => by simpa only [or_comm] using hEproper p hp) hWE1
  rw [hE0] at hU₀
  rw [hE1] at hU₁
  obtain ⟨ε, hε, hε1, hc₀in, hc₁in⟩ :=
    exists_common_small_width hU₀ hU₁ hc₀ hc₁ hc₀B hc₁B hc₀0 hc₁0
  have hsmall : Icc (-ε) ε ⊆ J := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hscale := scale_width hε
  let d₀ : ℝ → E3 := fun s => c₀ (ε * s)
  let d₁ : ℝ → E3 := fun s => c₁ (ε * s)
  have hd₀ : IsPLHomeomorphOn d₀ J (c₀ '' Icc (-ε) ε) :=
    hscale.trans (hc₀.restrict isHPolytope_Icc.isPolyhedron hsmall)
  have hd₁ : IsPLHomeomorphOn d₁ J (c₁ '' Icc (-ε) ε) :=
    hscale.trans (hc₁.restrict isHPolytope_Icc.isPolyhedron hsmall)
  have hd₀0 : d₀ 0 = E (0, 0) := by
    change c₀ (ε * 0) = E (0, 0)
    rw [mul_zero, hc₀0, hE0]
  have hd₁0 : d₁ 0 = E (1, 0) := by
    change c₁ (ε * 0) = E (1, 0)
    rw [mul_zero, hc₁0, hE1]
  obtain ⟨WE', E', hE', hE'E, hE'core, hE'proper, hE'end0, hE'end1⟩ :=
    exists_substrip_with_end_images hE hEproper hd₀ hd₁ hd₀0 hd₁0
      (fun s hs => hc₀in (hscale.bijOn.mapsTo hs))
      (fun s hs => hc₁in (hscale.bijOn.mapsTo hs))
  let Pε : Set (ℝ × ℝ) := I ×ˢ Icc (-ε) ε
  let WL' : Set E3 := L '' Pε
  let L' : ℝ × ℝ → E3 := fun p => L (p.1, ε * p.2)
  have hsub : Pε ⊆ Rect := prod_mono subset_rfl hsmall
  have hL' : IsPLHomeomorphOn L' Rect WL' :=
    (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.prodMap hscale).trans
      (hL.restrict (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  have hL'L : WL' ⊆ WL := image_subset_iff.mpr (hL.bijOn.mapsTo.mono_left hsub)
  have hd₀top (s : ℝ) (hs : s ∈ J) : D.wall (d₀ s, 1) = L' (0, s) := by
    change φ (φi (L (0, ε * s))) = L (0, ε * s)
    exact hφ.bijOn.invOn_invFunOn.2
      ((hLproper (0, ε * s) ⟨h0, hsmall (hscale.bijOn.mapsTo hs)⟩).mpr (Or.inl rfl))
  have hd₁top (s : ℝ) (hs : s ∈ J) : D.wall (d₁ s, 1) = L' (1, s) := by
    change φ (φi (L (1, ε * s))) = L (1, ε * s)
    exact hφ.bijOn.invOn_invFunOn.2
      ((hLproper (1, ε * s) ⟨h1, hsmall (hscale.bijOn.mapsTo hs)⟩).mpr (Or.inr rfl))
  refine ⟨{
    earlyRegion := WE'
    lateRegion := WL'
    early := E'
    late := L'
    early_product := hE'
    late_product := hL'
    early_subset := hE'E.trans hEE
    late_subset := hL'L.trans hLL
    early_center := fun t ht => (hE'core t ht).trans (hEcore t ht)
    late_center := ?_
    early_proper := hE'proper
    late_proper := ?_
    end0 := d₀
    end1 := d₁
    end0_product := hE'end0.symm ▸ hd₀
    end1_product := hE'end1.symm ▸ hd₁
    end0_zero := hd₀0.trans hE0
    end1_zero := hd₁0.trans hE1
    end0_top := hd₀top
    end1_top := hd₁top }⟩
  · intro t ht
    change L (t, ε * 0) = γ t
    rw [mul_zero]
    exact hLcore t ht
  · intro p hp
    exact hLproper (p.1, ε * p.2) ⟨hp.1, hsmall (hscale.bijOn.mapsTo hp.2)⟩

end RauzyN4.WalledDiskBoundaryStrips

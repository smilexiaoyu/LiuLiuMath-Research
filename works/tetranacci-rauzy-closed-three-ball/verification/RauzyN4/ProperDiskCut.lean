import RauzyN4.FiniteManifoldComplement
import RauzyN4.PlanarAnnulusSource

/-!
Cutting an actual finite three-manifold along a specified proper PL
disk.  The centered disk prism, its lateral boundary annulus, both
new disks, the compatible finite complementary manifold and all
literal carrier interfaces are constructed internally.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ProperDiskCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Disk : Set (Fin 3 → ℝ) := stdSimplex ℝ (Fin 3)
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Prism : Set ((Fin 3 → ℝ) × ℝ) := Disk ×ˢ Icc (-1 : ℝ) 1

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

private theorem frontier_standard_prism_image
    {P : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f Prism P) (hdim : Module.finrank ℝ E = 3) :
    frontier P = f '' (Disk ×ˢ ({-1, 1} : Set ℝ) ∪ Circle ×ˢ Icc (-1 : ℝ) 1) := by
  letI : DecidableEq (Fin 3 → ℝ) := Classical.decEq _
  obtain ⟨Q, hQfin, hQspace⟩ := (isPLBall_stdSimplex 2).isPolyhedron.exists_simplicialComplex
  letI : Finite Q.faces := hQfin.to_subtype
  have hQ : IsPLBall 2 Q.space := hQspace.symm ▸ isPLBall_stdSimplex 2
  have hi : IsPLHomeomorphOn (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) Disk Q.space := by
    rw [hQspace]
    exact (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  have hQbd : (boundaryComplex 2 Q).space = Circle := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex Q hi,
      simplexBoundary_stdVertices_space, image_id]
  have hf' : IsPLHomeomorphOn f (Q.space ×ˢ Icc (-1 : ℝ) 1) P := by rwa [hQspace]
  rw [hf'.frontier_prism_image Q hQ (by norm_num : (-1 : ℝ) < 1) hdim, hQspace, hQbd]

structure Data (N : Geometry.SimplicialComplex ℝ E) (D U : Set E)
    (r : (Fin 3 → ℝ) → E) where
  neighborhood : Geometry.SimplicialComplex ℝ E
  remainder : Geometry.SimplicialComplex ℝ E
  finite_neighborhood : neighborhood.faces.Finite
  finite_remainder : remainder.faces.Finite
  neighborhood_ball : IsPLBall 3 neighborhood.space
  remainder_manifold : IsCombinatorialManifoldWithBoundary 3 remainder
  prismMap : (Fin 3 → ℝ) × ℝ → E
  prism_product : IsPLHomeomorphOn prismMap Prism neighborhood.space
  prism_middle : ∀ x ∈ Disk, prismMap (x, 0) = r x
  neighborhood_region : neighborhood.space ⊆ N.space ∩ U
  disk_subset : D ⊆ neighborhood.space
  remainder_space : remainder.space = closure (N.space \ neighborhood.space)
  remainder_subset : remainder.space ⊆ N.space
  remainder_disjoint_disk : Disjoint remainder.space D
  cover : neighborhood.space ∪ remainder.space = N.space
  wall : Set E
  wallMap : E × ℝ → E
  wall_product : IsPLHomeomorphOn wallMap ((r '' Circle) ×ˢ Icc (-1 : ℝ) 1) wall
  wall_middle : ∀ x ∈ r '' Circle, wallMap (x, 0) = x
  wall_parameter : ∀ x ∈ Circle, ∀ t ∈ Icc (-1 : ℝ) 1, wallMap (r x, t) = prismMap (x, t)
  wall_eq : wall = prismMap '' (Circle ×ˢ Icc (-1 : ℝ) 1)
  boundary_trace : neighborhood.space ∩ (boundaryComplex 3 N).space = wall
  cap0 : Set E
  cap1 : Set E
  cap0Map : (Fin 3 → ℝ) → E
  cap1Map : (Fin 3 → ℝ) → E
  cap0_product : IsPLHomeomorphOn cap0Map Disk cap0
  cap1_product : IsPLHomeomorphOn cap1Map Disk cap1
  cap0_parameter : ∀ x ∈ Disk, cap0Map x = prismMap (x, -1)
  cap1_parameter : ∀ x ∈ Disk, cap1Map x = prismMap (x, 1)
  caps_disjoint : Disjoint cap0 cap1
  frontier_neighborhood : frontier neighborhood.space = wall ∪ cap0 ∪ cap1
  wall_cap0 : wall ∩ cap0 = cap0Map '' Circle
  wall_cap1 : wall ∩ cap1 = cap1Map '' Circle
  cap0_boundary : cap0Map '' Circle = wallMap '' ((r '' Circle) ×ˢ {(-1 : ℝ)})
  cap1_boundary : cap1Map '' Circle = wallMap '' ((r '' Circle) ×ˢ {(1 : ℝ)})
  seam : neighborhood.space ∩ remainder.space = cap0 ∪ cap1
  old_boundary_cut : remainder.space ∩ (boundaryComplex 3 N).space =
    closure ((boundaryComplex 3 N).space \ wall)
  remainder_boundary : (boundaryComplex 3 remainder).space =
    closure ((boundaryComplex 3 N).space \ wall) ∪ (cap0 ∪ cap1)

/-- No prism, collar, cutting complex or new disk pair is assumed.
The original disk is the exact middle slice of the produced prism,
and the two new disks are exactly the actual re-gluing interface. -/
theorem exists_actual_cut
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hdim : Module.finrank ℝ E = 3)
    {D U : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r Disk D) (hDN : D ⊆ N.space)
    (hproper : D ∩ (boundaryComplex 3 N).space = r '' Circle)
    (hU : IsOpen U) (hDU : D ⊆ U) : Nonempty (Data N D U r) := by
  obtain ⟨B₀, hB₀fin, hB₀, hB₀N, hB₀U, hDB₀, _, hDfront, hnear⟩ :=
    hN.exists_isPLBall_neighborhood_of_proper_disk hdim hr hDN hproper hU hDU
  letI : Finite B₀.faces := hB₀fin.to_subtype
  have hSboundary : (boundaryComplex 3 N).space ∩ B₀.space ⊆ frontier B₀.space := by
    intro x hx
    rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim B₀ hB₀.isCombinatorialManifoldWithBoundary]
    exact inter_boundaryComplex_space_subset_of_subset N B₀ hN
      hB₀.isCombinatorialManifoldWithBoundary hB₀N ⟨hx.2, hx.1⟩
  obtain ⟨P, f, hf, hPB₀, hzero, hside, hDP⟩ :=
    hB₀.exists_centered_prism_subset_of_boundary_neighborhood B₀ hdim hr hDB₀ hDfront hSboundary hnear
  obtain ⟨W, _, _, ρ, _, _, hP, _, _, _, hW, hWpoly,
    hρ, hρzero, hcompatible, _⟩ :=
    hf.exists_wall_and_caps_of_centered_prism hr hzero hdim
  let D₀ := f '' (Disk ×ˢ {(-1 : ℝ)})
  let D₁ := f '' (Disk ×ˢ {(1 : ℝ)})
  let r₀ : (Fin 3 → ℝ) → E := fun x => f (x, -1)
  let r₁ : (Fin 3 → ℝ) → E := fun x => f (x, 1)
  have hslice (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      IsPLHomeomorphOn (fun x => f (x, t)) Disk (f '' (Disk ×ˢ {t})) :=
    ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const t).trans
      (hf.restrict (isPolyhedron_prod_singleton (isPLBall_stdSimplex 2).isPolyhedron t)
        (fun p hp => ⟨hp.1, hp.2.symm ▸ ht⟩))
  have hr₀ : IsPLHomeomorphOn r₀ Disk D₀ := hslice (-1) (by norm_num)
  have hr₁ : IsPLHomeomorphOn r₁ Disk D₁ := hslice 1 (by norm_num)
  have hdis : Disjoint D₀ D₁ := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have hpP : p ∈ Prism := ⟨hp.1, hp.2.symm ▸ (by norm_num)⟩
    have hqP : q ∈ Prism := ⟨hq.1, hq.2.symm ▸ (by norm_num)⟩
    have heq := congrArg Prod.snd (hf.bijOn.injOn hpP hqP hqp.symm)
    have hpneg : p.2 = -1 := hp.2
    have hqpos : q.2 = 1 := hq.2
    linarith
  have hfront : frontier P = W ∪ D₀ ∪ D₁ := by
    rw [frontier_standard_prism_image hf hdim, image_union, ← singleton_union, prod_union, image_union, ← hW]
    change D₀ ∪ D₁ ∪ W = W ∪ D₀ ∪ D₁
    exact (union_comm (D₀ ∪ D₁) W).trans (union_assoc W D₀ D₁).symm
  have hmeet (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      W ∩ f '' (Disk ×ˢ {t}) = (fun x => f (x, t)) '' Circle := by
    have hsub : Disk ×ˢ {t} ⊆ Prism := fun p hp => ⟨hp.1, hp.2.symm ▸ ht⟩
    rw [hW, ← hf.bijOn.injOn.image_inter (prod_mono (fun _ hx => hx.1) subset_rfl) hsub,
      prod_inter_prod, inter_eq_left.mpr (show Circle ⊆ Disk from fun _ hx => hx.1),
      inter_eq_right.mpr (singleton_subset_iff.mpr ht), prod_singleton, image_image]
  have hmeet₀ : W ∩ D₀ = r₀ '' Circle := hmeet (-1) (by norm_num)
  have hmeet₁ : W ∩ D₁ = r₁ '' Circle := hmeet 1 (by norm_num)
  have hbound (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      (fun x => f (x, t)) '' Circle = ρ '' ((r '' Circle) ×ˢ {t}) := by
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      exact ⟨(r z, t), ⟨⟨z, hz, rfl⟩, rfl⟩, hcompatible z hz t ht⟩
    · rintro x ⟨⟨y, u⟩, ⟨⟨z, hz, hzy⟩, hu⟩, hxy⟩
      have hut : u = t := hu
      have he : (y, u) = (r z, t) := Prod.ext hzy.symm hut
      exact ⟨z, hz, (hcompatible z hz t ht).symm.trans
        ((congrArg ρ he).symm.trans hxy)⟩
  have hbd₀ : r₀ '' Circle = ρ '' ((r '' Circle) ×ˢ {(-1 : ℝ)}) := hbound (-1) (by norm_num)
  have hbd₁ : r₁ '' Circle = ρ '' ((r '' Circle) ×ˢ {(1 : ℝ)}) := hbound 1 (by norm_num)
  have htraceP : P ∩ (boundaryComplex 3 N).space = W := by
    rw [inter_comm]
    exact hside.trans hW.symm
  obtain ⟨B, hBfin, hBspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  letI : Finite B.faces := hBfin.to_subtype
  have hB : IsPLBall 3 B.space := hBspace.symm ▸ hP
  have hfB : IsPLHomeomorphOn f Prism B.space := hBspace.symm ▸ hf
  have hBN : B.space ⊆ N.space := hBspace.subset.trans (hPB₀.trans hB₀N)
  have hBU : B.space ⊆ U := hBspace.subset.trans (hPB₀.trans hB₀U)
  have hDB : D ⊆ B.space := hDP.trans hBspace.symm.subset
  have htrace : B.space ∩ (boundaryComplex 3 N).space = W := by rwa [hBspace]
  obtain ⟨Q, hQfin, hQspace⟩ := hWpoly.exists_simplicialComplex
  letI : Finite Q.faces := hQfin.to_subtype
  have hsidePL : IsPLHomeomorphOn f (Circle ×ˢ Icc (-1 : ℝ) 1) W := by
    have h := hf.restrict (circle_isPLSphere.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono (fun _ hx => hx.1) subset_rfl)
    rwa [← hW] at h
  have htime : IsPLHomeomorphOn (fun t : ℝ => 2 * t + (-1))
      (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) :=
    isPLHomeomorphOn_mul_add_Icc (m := 2) (c := -1)
      (a := 0) (b := 1) (a' := -1) (b' := 1)
      (by norm_num) (by ring) (by ring)
  have hwallStd : IsPLHomeomorphOn (f ∘ Prod.map id (fun t : ℝ => 2 * t + (-1)))
      (Circle ×ˢ Icc (0 : ℝ) 1) Q.space := by
    rw [hQspace]
    exact (circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_id.prodMap htime).trans hsidePL
  have hQ := (PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus Q hwallStd).1
  have htraceQ : B.space ∩ (boundaryComplex 3 N).space = Q.space := htrace.trans hQspace.symm
  obtain ⟨R, hRfin, hR, hRsp, hRN, hcover, hseam, hOld, hRboundary⟩ :=
    FiniteManifoldComplement.exists_actual_complement N B Q hN
      hB.isCombinatorialManifoldWithBoundary hQ hBN htraceQ
  letI : Finite R.faces := hRfin.to_subtype
  have hfrontB : (boundaryComplex 3 B).space = frontier P := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim B hB.isCombinatorialManifoldWithBoundary,
      hBspace]
  have hdiff : frontier P \ (boundaryComplex 3 N).space = frontier P \ W := by
    apply Subset.antisymm
    · rintro x ⟨hxF, hxN⟩
      exact ⟨hxF, fun hxW => hxN (htraceP.symm.subset hxW).2⟩
    · rintro x ⟨hxF, hxW⟩
      exact ⟨hxF, fun hxN => hxW (htraceP.subset ⟨hP.isPolyhedron.isClosed.frontier_subset hxF, hxN⟩)⟩
  have hdiffCaps : frontier P \ W =
      (D₀ \ r₀ '' Circle) ∪ (D₁ \ r₁ '' Circle) := by
    apply Subset.antisymm
    · rintro x ⟨hxF, hxW⟩
      rcases hfront.subset hxF with (hw | h0) | h1
      · exact False.elim (hxW hw)
      · exact Or.inl ⟨h0, fun hb => hxW (hmeet₀.symm.subset hb).1⟩
      · exact Or.inr ⟨h1, fun hb => hxW (hmeet₁.symm.subset hb).1⟩
    · rintro x (⟨hx0, hxb⟩ | ⟨hx1, hxb⟩)
      · exact ⟨hfront.symm.subset (Or.inl (Or.inr hx0)),
          fun hxW => hxb (hmeet₀.subset ⟨hxW, hx0⟩)⟩
      · exact ⟨hfront.symm.subset (Or.inr hx1),
          fun hxW => hxb (hmeet₁.subset ⟨hxW, hx1⟩)⟩
  have hclosedCaps : closure ((boundaryComplex 3 B).space \ (boundaryComplex 3 N).space) =
      D₀ ∪ D₁ := by
    rw [hfrontB, hdiff, hdiffCaps, closure_union,
      hr₀.closure_sdiff_image_stdSimplexBoundary, hr₁.closure_sdiff_image_stdSimplexBoundary]
  have hseam' : B.space ∩ R.space = D₀ ∪ D₁ := hseam.trans hclosedCaps
  have hOld' : R.space ∩ (boundaryComplex 3 N).space =
      closure ((boundaryComplex 3 N).space \ W) := by rwa [hQspace] at hOld
  have hOldDiff : (boundaryComplex 3 N).space \ B.space =
      (boundaryComplex 3 N).space \ W := by
    apply Subset.antisymm
    · rintro x ⟨hxN, hxB⟩
      exact ⟨hxN, fun hxW => hxB (htrace.symm.subset hxW).1⟩
    · rintro x ⟨hxN, hxW⟩
      exact ⟨hxN, fun hxB => hxW (htrace.subset ⟨hxB, hxN⟩)⟩
  have hRboundary' : (boundaryComplex 3 R).space =
      closure ((boundaryComplex 3 N).space \ W) ∪ (D₀ ∪ D₁) := by
    rwa [hOldDiff, hclosedCaps] at hRboundary
  have hRD : Disjoint R.space D := by
    apply disjoint_left.mpr
    intro x hxR hxD
    have hxcap := hseam'.subset ⟨hDB hxD, hxR⟩
    obtain ⟨y, hy, rfl⟩ := hr.bijOn.surjOn hxD
    have hyP : (y, (0 : ℝ)) ∈ Prism := ⟨hy, by norm_num⟩
    rcases hxcap with ⟨p, hp, hpy⟩ | ⟨p, hp, hpy⟩
    · have ht' : p.2 = -1 := hp.2
      have hpP : p ∈ Prism := ⟨hp.1, ht'.symm ▸ (by norm_num)⟩
      have hfeq : f p = f (y, 0) := hpy.trans (hzero y hy).symm
      have heq := congrArg Prod.snd (hf.bijOn.injOn hpP hyP hfeq)
      linarith
    · have ht' : p.2 = 1 := hp.2
      have hpP : p ∈ Prism := ⟨hp.1, ht'.symm ▸ (by norm_num)⟩
      have hfeq : f p = f (y, 0) := hpy.trans (hzero y hy).symm
      have heq := congrArg Prod.snd (hf.bijOn.injOn hpP hyP hfeq)
      linarith
  exact ⟨{
    neighborhood := B
    remainder := R
    finite_neighborhood := hBfin
    finite_remainder := hRfin
    neighborhood_ball := hB
    remainder_manifold := hR
    prismMap := f
    prism_product := hfB
    prism_middle := hzero
    neighborhood_region := fun _ hx => ⟨hBN hx, hBU hx⟩
    disk_subset := hDB
    remainder_space := hRsp
    remainder_subset := hRN
    remainder_disjoint_disk := hRD
    cover := hcover
    wall := W
    wallMap := ρ
    wall_product := hρ
    wall_middle := hρzero
    wall_parameter := hcompatible
    wall_eq := hW
    boundary_trace := htrace
    cap0 := D₀
    cap1 := D₁
    cap0Map := r₀
    cap1Map := r₁
    cap0_product := hr₀
    cap1_product := hr₁
    cap0_parameter := fun _ _ => rfl
    cap1_parameter := fun _ _ => rfl
    caps_disjoint := hdis
    frontier_neighborhood := by rwa [hBspace]
    wall_cap0 := hmeet₀
    wall_cap1 := hmeet₁
    cap0_boundary := hbd₀
    cap1_boundary := hbd₁
    seam := hseam'
    old_boundary_cut := hOld'
    remainder_boundary := hRboundary'
  }⟩

end RauzyN4.ProperDiskCut

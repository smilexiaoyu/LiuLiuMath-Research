import RauzyN4.PinnedLoopCompatible

/-!
Explicit finite PL collar shrinking.  The target is the actual carrier
with the open boundary strip removed.  The intermediate product and
neighborhood proofs are reproduced here so the proof uses the pinned
accepted closure rather than an unverified vendor import.

The elementary proofs are adapted from BicollarBands and
CollarCoreShrinking (DifferentialGeometry contributors, Apache 2.0).
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CollarCoreShift

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isCombinatorialManifoldWithBoundary_of_space_eq_prod_Icc
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsCombinatorialManifold 2 L)
    {a b : ℝ} (hab : a < b) (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    IsCombinatorialManifoldWithBoundary 3 T := by
  apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods T
  intro p hp
  rw [hT] at hp ⊢
  obtain ⟨D, hD, hDL, hDnhds⟩ :=
    hL.exists_isPLBall_subset_of_mem_nhds hp.1 (U := univ) Filter.univ_mem
  refine ⟨D ×ˢ Icc a b, isPLBall_three_prod hD (isPLBall_Icc hab),
    prod_mono (hDL.trans inter_subset_left) subset_rfl, ?_⟩
  rw [show p = (p.1, p.2) from rfl, nhdsWithin_prod_eq]
  exact Filter.prod_mem_prod hDnhds self_mem_nhdsWithin

open Classical in
private theorem boundaryComplex_space_of_space_eq_prod_Icc [d : DecidableEq (E × ℝ)]
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] (hL : IsCombinatorialManifold 2 L)
    {a b : ℝ} (hab : a < b) (T : Geometry.SimplicialComplex ℝ (E × ℝ)) [Finite T.faces]
    (hT : T.space = L.space ×ˢ Icc a b) :
    (boundaryComplex 3 T).space = L.space ×ˢ {a, b} := by
  have hd : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst hd
  let _ : DecidableEq (E × ℝ) := fun x y => Classical.propDecidable (x = y)
  have hTm := isCombinatorialManifoldWithBoundary_of_space_eq_prod_Icc hL hab T hT
  have key : ∀ y ∈ L.space, ∀ t ∈ Icc a b,
      ((y, t) ∈ (boundaryComplex 3 T).space ↔ t = a ∨ t = b) := by
    intro y hy t ht
    obtain ⟨D, hD, hDL, hDnhds⟩ :=
      hL.exists_isPLBall_subset_of_mem_nhds hy (U := univ) Filter.univ_mem
    have hDL' : D ⊆ L.space := hDL.trans inter_subset_left
    have hyD : y ∈ D := mem_of_mem_nhdsWithin hy hDnhds
    obtain ⟨Dc, hDcfin, hDcspace⟩ := hD.isPolyhedron.exists_simplicialComplex
    let _ : Finite Dc.faces := hDcfin.to_subtype
    have hDc : IsPLBall 2 Dc.space := hDcspace.symm ▸ hD
    have hprism : IsPLBall 3 (D ×ˢ Icc a b) := isPLBall_three_prod hD (isPLBall_Icc hab)
    obtain ⟨TD, hTDfin, hTDspace⟩ := hprism.isPolyhedron.exists_simplicialComplex
    let _ : Finite TD.faces := hTDfin.to_subtype
    have hTD : IsCombinatorialManifoldWithBoundary 3 TD :=
      IsPLBall.isCombinatorialManifoldWithBoundary (hTDspace.symm ▸ hprism)
    have hTDT : TD.space ⊆ T.space := by
      rw [hTDspace, hT]
      exact prod_mono hDL' subset_rfl
    have hzTD : (y, t) ∈ TD.space := by
      rw [hTDspace]
      exact ⟨hyD, ht⟩
    have hnhds : TD.space ∈ 𝓝[T.space] (y, t) := by
      rw [hTDspace, hT, nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod hDnhds self_mem_nhdsWithin
    have h1 : (y, t) ∈ (boundaryComplex 3 TD).space ↔ (y, t) ∈ (boundaryComplex 3 T).space :=
      mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin T TD hTm hTD hTDT hzTD hnhds
    have h2 : (boundaryComplex 3 TD).space =
        Dc.space ×ˢ {a, b} ∪ (boundaryComplex 2 Dc).space ×ˢ Icc a b :=
      boundaryComplex_space_prism (d := fun x y => Classical.propDecidable (x = y))
        Dc hDc hab TD (by rw [hTDspace, hDcspace])
    have hDcL : Dc.space ⊆ L.space := by
      rw [hDcspace]
      exact hDL'
    have hyDc : y ∈ Dc.space := by
      rw [hDcspace]
      exact hyD
    have hDcnhds : Dc.space ∈ 𝓝[L.space] y := by
      rw [hDcspace]
      exact hDnhds
    have hyB : y ∉ (boundaryComplex 2 Dc).space := by
      intro hyB
      have h := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin L Dc
        hL.isCombinatorialManifoldWithBoundary hDc.isCombinatorialManifoldWithBoundary hDcL hyDc
        hDcnhds).mp hyB
      obtain ⟨s, hs, _⟩ := (boundaryComplex 2 L).mem_space_iff.mp h
      rw [hL.boundaryComplex_faces_eq_empty L] at hs
      exact hs
    refine h1.symm.trans ?_
    rw [h2]
    constructor
    · rintro (⟨-, hab'⟩ | ⟨hyB', -⟩)
      · exact hab'
      · exact absurd hyB' hyB
    · intro hab'
      exact Or.inl ⟨hyDc, hab'⟩
  ext ⟨y, t⟩
  constructor
  · intro h
    have hz := boundaryComplex_space_subset 3 T h
    rw [hT] at hz
    exact ⟨hz.1, (key y hz.1 t hz.2).mp h⟩
  · rintro ⟨hy, ht⟩
    have htI : t ∈ Icc a b := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
    exact (key y hy t htI).mpr ht

open Classical in
private theorem collar_image_mem_nhdsWithin
    {K L : Geometry.SimplicialComplex ℝ E} [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : IsCombinatorialManifold 2 L)
    {a b : ℝ} (hab : a < b) {ρ : E × ℝ → E} {W : Set E}
    (hρ : IsPLHomeomorphOn ρ (L.space ×ˢ Icc a b) W) (hWK : W ⊆ K.space)
    {z : E × ℝ} (hz : z ∈ L.space ×ˢ Ioo a b) :
    W ∈ 𝓝[K.space] ρ z := by
  obtain ⟨T, hTfin, hT⟩ := ((isPolyhedron_space L).prod
    (isHPolytope_Icc (a := a) (b := b)).isPolyhedron).exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hTm := isCombinatorialManifoldWithBoundary_of_space_eq_prod_Icc hL hab T hT
  have hρT : IsPLHomeomorphOn ρ T.space W := by
    rw [hT]
    exact hρ
  have hzT : z ∈ T.space := by
    rw [hT]
    exact ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  refine hρT.image_mem_nhdsWithin_of_notMem_boundaryComplex T K hTm hK hWK hzT ?_
    self_mem_nhdsWithin
  intro hB
  have h := (boundaryComplex_space_of_space_eq_prod_Icc
    (d := fun x y => Classical.propDecidable (x = y)) hL hab T hT).subset hB
  rcases h.2 with h | h
  · exact hz.2.1.ne' h
  · exact hz.2.2.ne h


private theorem isPLHomeomorphOn_collar_shift :
    IsPLHomeomorphOn (fun t : ℝ => 1 + t / 2) (Icc 0 2) (Icc 1 2) := by
  have hpl : IsPiecewiseAffineOn (fun t : ℝ => 1 + t / 2) (Icc 0 2) := by
    convert isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.const ℝ ℝ (1 : ℝ) + (1 / 2 : ℝ) • AffineMap.id ℝ ℝ)
      (isHPolytope_Icc (a := (0 : ℝ)) (b := 2)) using 1
    ext t
    simp [div_eq_mul_inv, mul_comm]
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron hpl
  refine ⟨fun t ht => ?_, fun s _ t _ hst => ?_, fun t ht => ?_⟩
  · constructor <;> linarith [ht.1, ht.2]
  · linarith
  · refine ⟨2 * (t - 1), ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    ring

open Classical in
theorem exists_collar_core_map
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {W : Set E} {c : E × ℝ → E}
    (hc : IsPLHomeomorphOn c ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 2) W)
    (hWK : W ⊆ K.space)
    (hbottom : ∀ x ∈ (boundaryComplex 3 K).space, c (x, 0) = x) :
    ∃ s : E → E,
      IsPLHomeomorphOn s K.space
        (K.space \ c '' ((boundaryComplex 3 K).space ×ˢ Ico (0 : ℝ) 1)) ∧
      EqOn s id (K.space \ W) ∧
      ∀ x ∈ (boundaryComplex 3 K).space, ∀ t ∈ Icc (0 : ℝ) 2,
        s (c (x, t)) = c (x, 1 + t / 2) := by
  let L := boundaryComplex 3 K
  let _ : Finite L.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hL : IsCombinatorialManifold 2 L := isCombinatorialManifold_boundaryComplex K hK
  have hS : IsPolyhedron L.space := isPolyhedron_space L
  have hP : IsPolyhedron (L.space ×ˢ Icc (0 : ℝ) 2) :=
    hS.prod isHPolytope_Icc.isPolyhedron
  have hW : IsPolyhedron W := by
    rw [← hc.image_eq]
    exact hP.image_of_isPiecewiseAffineOn hc.isPiecewiseAffineOn hc.bijOn.injOn
  let R := closure (K.space \ W)
  have hR : IsPolyhedron R := (isPolyhedron_space K).closure_sdiff hW
  have hRK : R ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hnhds := hc.mem_nhdsSetWithin_boundaryComplex K hK (by norm_num) hWK hbottom
  have hseam : W ∩ R ⊆ c '' (L.space ×ˢ {(2 : ℝ)}) := by
    rintro y ⟨hyW, hyR⟩
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hc.bijOn.surjOn hyW
    by_cases ht2 : t = 2
    · exact ⟨(x, t), ⟨hx, ht2⟩, rfl⟩
    have hyn : W ∈ 𝓝[K.space] c (x, t) := by
      by_cases ht0 : t = 0
      · subst t
        rw [hbottom x hx]
        obtain ⟨O, hO, hSO, hOW⟩ := mem_nhdsSetWithin.mp hnhds
        exact mem_nhdsWithin.mpr ⟨O, hO, hSO hx, hOW⟩
      · exact collar_image_mem_nhdsWithin hK hL (by norm_num) hc hWK
          ⟨hx, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht2⟩
    obtain ⟨O, hO, hyO, hOW⟩ := mem_nhdsWithin.mp hyn
    obtain ⟨z, hzO, hz⟩ := mem_closure_iff.mp hyR O hO hyO
    exact (hz.2 (hOW ⟨hzO, hz.1⟩)).elim
  let V := c '' (L.space ×ˢ Icc (1 : ℝ) 2)
  have hsub : L.space ×ˢ Icc (1 : ℝ) 2 ⊆ L.space ×ˢ Icc (0 : ℝ) 2 :=
    prod_mono subset_rfl (fun _ ht => ⟨le_trans (by norm_num) ht.1, ht.2⟩)
  have hVW : V ⊆ W := (image_mono hsub).trans hc.image_eq.subset
  let f := c ∘ Prod.map id (fun t : ℝ => 1 + t / 2) ∘
    Function.invFunOn c (L.space ×ˢ Icc (0 : ℝ) 2)
  have hf : IsPLHomeomorphOn f W V := hc.symm.trans
    ((hS.isPLHomeomorphOn_id.prodMap isPLHomeomorphOn_collar_shift).trans
      (hc.restrict (hS.prod isHPolytope_Icc.isPolyhedron) hsub))
  have hfc : ∀ x ∈ L.space, ∀ t ∈ Icc (0 : ℝ) 2,
      f (c (x, t)) = c (x, 1 + t / 2) := by
    intro x hx t ht
    change c (Prod.map id (fun t : ℝ => 1 + t / 2)
      (Function.invFunOn c (L.space ×ˢ Icc (0 : ℝ) 2) (c (x, t)))) = _
    rw [hc.bijOn.invOn_invFunOn.1 (show (x, t) ∈
      (boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 2 from ⟨hx, ht⟩)]
    rfl
  have hfix : EqOn f id (W ∩ R) := by
    intro y hy
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hseam hy
    have ht2 : t = 2 := ht
    subst t
    rw [hfc x hx 2 (by norm_num)]
    norm_num
  have hmeet : f '' (W ∩ R) = V ∩ R := by
    rw [hfix.image_eq, image_id]
    apply Subset.antisymm
    · intro y hy
      refine ⟨?_, hy.2⟩
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hseam hy
      exact ⟨(x, t), ⟨hx, by rw [show t = 2 from ht]; norm_num⟩, rfl⟩
    · exact fun _ hy => ⟨hVW hy.1, hy.2⟩
  have hcover : W ∪ R = K.space := by
    apply Subset.antisymm (union_subset hWK hRK)
    intro y hy
    by_cases hyW : y ∈ W
    · exact Or.inl hyW
    · exact Or.inr (subset_closure ⟨hy, hyW⟩)
  have htarget : V ∪ R = K.space \ c '' (L.space ×ˢ Ico (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro y (hyV | hyR)
      · refine ⟨hWK (hVW hyV), ?_⟩
        obtain ⟨z, hz, rfl⟩ := hyV
        rintro ⟨w, hw, hwz⟩
        have heq := hc.bijOn.injOn ⟨hw.1, hw.2.1, hw.2.2.le.trans (by norm_num)⟩
          (hsub hz) hwz
        have := congrArg Prod.snd heq
        linarith [hw.2.2, hz.2.1]
      · refine ⟨hRK hyR, ?_⟩
        rintro ⟨z, hz, rfl⟩
        have hzP : z ∈ L.space ×ˢ Icc (0 : ℝ) 2 :=
          ⟨hz.1, hz.2.1, hz.2.2.le.trans (by norm_num)⟩
        obtain ⟨w, hw, hwz⟩ := hseam ⟨hc.bijOn.mapsTo hzP, hyR⟩
        have hwP : w ∈ L.space ×ˢ Icc (0 : ℝ) 2 :=
          ⟨hw.1, by rw [show w.2 = 2 from hw.2]; norm_num⟩
        have heq := congrArg Prod.snd (hc.bijOn.injOn hwP hzP hwz)
        have hw2 : w.2 = 2 := hw.2
        linarith [hz.2.2]
    · rintro y ⟨hyK, hycut⟩
      by_cases hyW : y ∈ W
      · left
        obtain ⟨z, hz, rfl⟩ := hc.bijOn.surjOn hyW
        refine ⟨z, ⟨hz.1, ?_, hz.2.2⟩, rfl⟩
        by_contra hz1
        exact hycut ⟨z, ⟨hz.1, hz.2.1, lt_of_not_ge hz1⟩, rfl⟩
      · exact Or.inr (subset_closure ⟨hyK, hyW⟩)
  have hs := hf.piecewise hR.isPLHomeomorphOn_id hW hR hfix hmeet
  rw [hcover, htarget] at hs
  refine ⟨W.piecewise f id, hs, ?_, ?_⟩
  · exact fun y hy => W.piecewise_eq_of_notMem f id hy.2
  · intro x hx t ht
    rw [W.piecewise_eq_of_mem f id (hc.bijOn.mapsTo ⟨hx, ht⟩)]
    exact hfc x hx t ht


end RauzyN4.CollarCoreShift


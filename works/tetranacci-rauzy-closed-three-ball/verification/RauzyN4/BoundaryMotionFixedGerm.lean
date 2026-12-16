/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The collar extension is adapted from Section34BoundaryMotionExtension,
with the actual fixed-neighbourhood statement proved and retained.
-/
import RauzyN4.RootSurfaceCollar
import RauzyN4.FixedSideDiskMotion

/-!
An actual boundary motion supported in a disk extends over the same
finite three-manifold.  At every boundary point outside that disk the
extension is the identity on a relative neighbourhood.  This is the
localisation needed to cancel an outer link motion without changing
the already constructed conical germ at its apex.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BoundaryMotionFixedGerm

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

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

/-- The collar is an internal output of the actual manifold.  A fixed
cylinder over a relative neighbourhood on its boundary becomes a fixed
relative neighbourhood in the whole manifold. -/
theorem exists_extension_of_pseudoisotopy_fixed_on
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {u : E → E} {Φ : E × ℝ → E × ℝ}
    (hΦ : IsPLHomeomorphOn Φ
      ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 1)
      ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 1))
    (hΦ₀ : ∀ x ∈ (boundaryComplex 3 K).space, Φ (x, 0) = (x, 0))
    (hΦ₁ : ∀ x ∈ (boundaryComplex 3 K).space, Φ (x, 1) = (u x, 1))
    {Z : Set E} (hΦfix : EqOn Φ id (Z ×ˢ Icc (0 : ℝ) 1)) :
    ∃ F : E → E, IsPLHomeomorphOn F K.space K.space ∧
      EqOn F u (boundaryComplex 3 K).space ∧
      ∀ x ∈ (boundaryComplex 3 K).space, Z ∈ 𝓝[(boundaryComplex 3 K).space] x →
        ∀ᶠ y in 𝓝[K.space] x, F y = y := by
  let B := boundaryComplex 3 K
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex K hK
  obtain ⟨W, ρ, hW, hWK, hWnhds, hρ, hzero, -, -⟩ := hK.exists_collar K
  let rev : E × ℝ → E × ℝ := fun z => (z.1, 1 - z.2)
  have hrev : IsPLHomeomorphOn rev (B.space ×ˢ Icc (0 : ℝ) 1)
      (B.space ×ˢ Icc (0 : ℝ) 1) :=
    ((isPolyhedron_space B).isPLHomeomorphOn_id.prodMap
      isPLHomeomorphOn_one_sub_Icc).congr (fun _ _ => rfl)
  let Ψ := rev ∘ Φ ∘ rev
  have hΨ : IsPLHomeomorphOn Ψ (B.space ×ˢ Icc (0 : ℝ) 1)
      (B.space ×ˢ Icc (0 : ℝ) 1) := (hrev.trans hΦ).trans hrev
  have hΨ₀ (x : E) (hx : x ∈ B.space) : Ψ (x, 0) = (u x, 0) := by
    simp only [Ψ, rev, Function.comp_apply, sub_zero, hΦ₁ x hx, sub_self]
  have hΨ₁ (x : E) (hx : x ∈ B.space) : Ψ (x, 1) = (x, 1) := by
    simp only [Ψ, rev, Function.comp_apply, sub_self, hΦ₀ x hx, sub_zero]
  have hΨfix : EqOn Ψ id (Z ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have htr : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change rev (Φ (x, 1 - t)) = (x, t)
    rw [hΦfix (show (x, 1 - t) ∈ Z ×ˢ Icc (0 : ℝ) 1 from ⟨hx, htr⟩)]
    change (x, 1 - (1 - t)) = (x, t)
    congr 1
    ring
  let invρ := Function.invFunOn ρ (B.space ×ˢ Icc (0 : ℝ) 1)
  let f := ρ ∘ Ψ ∘ invρ
  have hf : IsPLHomeomorphOn f W W := (hρ.symm.trans hΨ).trans hρ
  have hfρ (z : E × ℝ) (hz : z ∈ B.space ×ˢ Icc (0 : ℝ) 1) :
      f (ρ z) = ρ (Ψ z) := by
    change ρ (Ψ (invρ (ρ z))) = ρ (Ψ z)
    exact congrArg (fun w : E × ℝ => ρ (Ψ w))
      (hρ.bijOn.invOn_invFunOn.1 hz)
  let R := closure (K.space \ W)
  have hR : IsPolyhedron R := (isPolyhedron_space K).closure_sdiff hW
  have hRK : R ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hWpoint (x : E) (hx : x ∈ B.space) : W ∈ 𝓝[K.space] x := by
    obtain ⟨O, hO, hBO, hOW⟩ := mem_nhdsSetWithin.mp hWnhds
    exact mem_nhdsWithin.mpr ⟨O, hO, hBO hx, hOW⟩
  have havoid {x : E} (hx : x ∈ R) (hn : W ∈ 𝓝[K.space] x) : False := by
    obtain ⟨V, hV, hVW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
    obtain ⟨y, hyV, hyK, hyW⟩ := mem_closure_iff_nhds.mp hx V hV
    exact hyW (hVW ⟨hyV, hyK⟩)
  have hmeet : W ∩ R ⊆ ρ '' (B.space ×ˢ ({1} : Set ℝ)) := by
    intro x hx
    obtain ⟨⟨y, t⟩, ⟨hy, ht₀, ht₁⟩, rfl⟩ := hρ.bijOn.surjOn hx.1
    have ht : t = 1 := by
      by_contra ht
      have htlt : t < 1 := lt_of_le_of_ne ht₁ ht
      rcases eq_or_lt_of_le ht₀ with htzero | htpos
      · have ht' : t = 0 := htzero.symm
        subst t
        exact havoid (hzero y hy ▸ hx.2) (hWpoint y hy)
      · exact havoid hx.2
          (collar_image_mem_nhdsWithin hK hB zero_lt_one hρ hWK ⟨hy, htpos, htlt⟩)
    exact ⟨(y, t), ⟨hy, ht⟩, rfl⟩
  have hfix : EqOn f id (W ∩ R) := by
    intro x hx
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hmeet hx
    have ht' : t = 1 := ht
    subst t
    rw [hfρ (y, 1) ⟨hy, by norm_num⟩, hΨ₁ y hy]
    rfl
  obtain ⟨F, hF, hFf, -⟩ := exists_isPLHomeomorphOn_union hW hR hf
    hR.isPLHomeomorphOn_id hfix (fun x hx => ⟨x, hx, hfix hx⟩)
  have hcover : W ∪ R = K.space := by
    apply Subset.antisymm (union_subset hWK hRK)
    intro x hx
    by_cases hxW : x ∈ W
    · exact Or.inl hxW
    · exact Or.inr (subset_closure ⟨hx, hxW⟩)
  rw [hcover] at hF
  have hFρfix (z : E × ℝ) (hz : z ∈ B.space ×ˢ Icc (0 : ℝ) 1) (hzZ : z.1 ∈ Z) :
      F (ρ z) = ρ z := by
    rw [hFf (hρ.bijOn.mapsTo hz), hfρ z hz, hΨfix ⟨hzZ, hz.2⟩]
    rfl
  refine ⟨F, hF, ?_, ?_⟩
  · intro x hx
    have hxW : x ∈ W := hzero x hx ▸ hρ.bijOn.mapsTo ⟨hx, by norm_num⟩
    have hux : u x ∈ B.space := by
      have hh := (hΦ.bijOn.mapsTo (show (x, 1) ∈ B.space ×ˢ Icc (0 : ℝ) 1 from
        ⟨hx, by norm_num⟩)).1
      rwa [hΦ₁ x hx] at hh
    rw [hFf hxW, ← hzero x hx, hfρ (x, 0) ⟨hx, by norm_num⟩, hΨ₀ x hx]
    rw [hzero x hx]
    exact hzero (u x) hux
  · intro x hx hZn
    have hxW : x ∈ W := hzero x hx ▸ hρ.bijOn.mapsTo ⟨hx, by norm_num⟩
    have hinvx : invρ x = (x, 0) := by
      calc
        invρ x = invρ (ρ (x, 0)) := congrArg invρ (hzero x hx).symm
        _ = (x, 0) := hρ.bijOn.invOn_invFunOn.1 ⟨hx, by norm_num⟩
    obtain ⟨O, hO, hxO, hOZ⟩ := mem_nhdsWithin.mp hZn
    have hOpen : IsOpen (O ×ˢ (univ : Set ℝ)) := hO.prod isOpen_univ
    have hinvO : invρ x ∈ O ×ˢ (univ : Set ℝ) := by
      rw [hinvx]
      exact ⟨hxO, mem_univ _⟩
    have hpre : invρ ⁻¹' (O ×ˢ (univ : Set ℝ)) ∈ 𝓝[W] x :=
      (hρ.symm.isPiecewiseAffineOn.continuousOn x hxW) (hOpen.mem_nhds hinvO)
    have hle : 𝓝[K.space] x ≤ 𝓝[W] x :=
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr (hWpoint x hx))
    filter_upwards [hWpoint x hx, hle hpre] with y hyW hyO
    have hinvY := hρ.symm.bijOn.mapsTo hyW
    have hzZ : (invρ y).1 ∈ Z := hOZ ⟨hyO.1, hinvY.1⟩
    calc
      F y = F (ρ (invρ y)) := congrArg F (hρ.bijOn.invOn_invFunOn.2 hyW).symm
      _ = ρ (invρ y) := hFρfix (invρ y) hinvY hzZ
      _ = y := hρ.bijOn.invOn_invFunOn.2 hyW

/-- The actual disk-supported boundary map supplies its own fixed-side
pseudoisotopy and collar extension.  Every other boundary point has an
actual fixed relative neighbourhood, including a cone apex outside the
outer link disk. -/
theorem exists_extension_of_disk_support
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {N : Set E} {n : (Fin 3 → ℝ) → E}
    (hn : IsPLHomeomorphOn n (stdSimplex ℝ (Fin 3)) N)
    (hNB : N ⊆ (boundaryComplex 3 K).space)
    {u : E → E}
    (hu : IsPLHomeomorphOn u (boundaryComplex 3 K).space (boundaryComplex 3 K).space)
    (hfix : EqOn u id (closure ((boundaryComplex 3 K).space \ N)))
    (huN : u '' N = N) :
    ∃ F : E → E, IsPLHomeomorphOn F K.space K.space ∧
      EqOn F u (boundaryComplex 3 K).space ∧
      ∀ x ∈ (boundaryComplex 3 K).space, x ∉ N →
        ∀ᶠ y in 𝓝[K.space] x, F y = y := by
  letI : Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype
  obtain ⟨Φ, hΦ, hΦ₀, hΦ₁, hΦfix⟩ := FixedSideDiskMotion.exists_disk_supported_pseudoisotopy
    (boundaryComplex 3 K) (isCombinatorialManifold_boundaryComplex K hK)
    hn hNB hu hfix huN
  obtain ⟨F, hF, hFu, hFgerm⟩ :=
    exists_extension_of_pseudoisotopy_fixed_on K hK hΦ hΦ₀ hΦ₁ hΦfix
  refine ⟨F, hF, hFu, fun x hx hxN => hFgerm x hx ?_⟩
  have hNclosed : IsClosed N := (show IsPLBall 2 N from ⟨n, hn⟩).isPolyhedron.isClosed
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hNclosed.isOpen_compl.mem_nhds hxN)] with y hy hyN
  exact subset_closure ⟨hy, hyN⟩

end RauzyN4.BoundaryMotionFixedGerm

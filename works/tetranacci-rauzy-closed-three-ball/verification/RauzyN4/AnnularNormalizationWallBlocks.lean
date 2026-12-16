import RauzyN4.AnnularNormalizationWallGeneric

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors

Adapted to actual finite regular-closed polyhedral source surfaces.
Only compact polyhedral carrier and regular-closedness replace the disk
domain field; every geometric construction and proof is retained.
-/

noncomputable section
open Set Topology Classical Metric
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

universe u

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem AdmissibleVertexMap.normal_simplicialMap_clauses {D : FiniteSurfaceMap M}
    {BdM C V : Set M} (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} (hVs : V ⊆ ec.source)
    (hCchart : ∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x))
    (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)
    {Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    (hsub : IsSubdivision R Rc)
    (hlinear : ∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      EqOn (fun x => ec (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {τ : ℝ}
    (hadm : AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ) :
    (∀ x ∈ Rc.space, 0 ≤ ℓ (simplicialMap R φ x)) ∧
      ∀ x ∈ Rc.space, ℓ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space := by
  obtain ⟨-, hBvL, -, -, hBv0, hBvpos⟩ := hadm
  have hRsp : R.space = Rc.space := hsub.space_eq
  have hvR : ∀ v ∈ R.vertices, v ∈ Rc.space := fun v hv =>
    hRsp ▸ R.convexHull_subset_space hv (subset_convexHull ℝ _ (Finset.mem_singleton_self v))
  have hsrc : ∀ x ∈ Rc.space, D x ∈ ec.source := fun x hx => hVs (hRV hx)
  have hlin' : ∀ x ∈ Rc.space, simplicialMap R (fun v => ec (D v)) x = ec (D x) := fun x hx =>
    simplicialMap_eq_of_affine_faces R hlinear (hRsp ▸ hx)
  have hℓD : ∀ x ∈ Rc.space, (ℓ (ec (D x)) = 0 ↔ x ∈ Lc.space) := by
    intro x hx
    rw [← hBdchart (D x) (hsrc x hx), hLspace]
    constructor
    · intro hB
      have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := ⟨hRdom hx, hB⟩
      rw [hproper] at hmem
      exact ⟨hx, hmem⟩
    · rintro ⟨-, hfr⟩
      have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := by rw [hproper]; exact hfr
      exact hmem.2
  have hℓD0 : ∀ x ∈ Rc.space, 0 ≤ ℓ (ec (D x)) := fun x hx =>
    (hCchart (D x) (hsrc x hx)).mp (hmapC (hRdom hx))
  have hℓφ0 : ∀ v ∈ R.vertices, 0 ≤ ℓ (φ v) := by
    intro v hv
    by_cases hB : v ∈ Bv
    · exact (hBv0 v hv hB).ge
    · exact (hBvpos v hv hB).le
  have hℓeq : ∀ v ∈ R.vertices, (ℓ (φ v) = 0 ↔ ℓ (ec (D v)) = 0) := by
    intro v hv
    rw [hℓD v (hvR v hv), ← hBvL v hv]
    constructor
    · intro h0
      by_contra hB
      exact (hBvpos v hv hB).ne' h0
    · exact hBv0 v hv
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [linearMap_simplicialMap R φ ℓ x]
    exact simplicialMap_nonneg_of_nonneg_vertices R _ hℓφ0 (hRsp ▸ hx)
  · rw [linearMap_simplicialMap R φ ℓ x, simplicialMap_eq_zero_iff_of_eq_zero_on_vertices R
      (ℓ ∘ φ) (fun v => ℓ (ec (D v))) hℓφ0 (fun v hv => hℓD0 v (hvR v hv)) hℓeq (hRsp ▸ hx)]
    have e : simplicialMap R (fun v => ℓ (ec (D v))) x = ℓ (ec (D x)) := by
      have h1 := linearMap_simplicialMap R (fun v => ec (D v)) ℓ x
      rw [hlin' x hx] at h1
      exact h1.symm
    rw [e]
    exact hℓD x hx

open Classical in
theorem wallProductBlocks_stable_on_fixedSubdivision [CompactSpace M] (D : FiniteSurfaceMap M)
    {BdM C Z W V Kt : Set M} {ι : Type}
    (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)}
    {η κ δ ε τ₀ : ℝ} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (hfiber : ∀ y, (D.domain ∩ ⇑D ⁻¹' {y}).encard ≤ 2)
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) (hZclosed : IsClosed Z)
    (hVopen : IsOpen V) (hVec : closure V ⊆ (ecf i₀).source) (hWV : closure W ⊆ V)
    (hVE : closure V ⊆ interior (Eb i₀))
    (Rc Lc Ac R T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Nb : Set (EuclideanSpace ℝ (Fin 2))}
    (hRfin : Rc.faces.Finite) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    (hΩ : IsOpen Ω) (hΩcover : D.domain ∩ ⇑D ⁻¹' closure W ⊆ Ω)
    (hΩR : D.domain ∩ Ω ⊆ Rc.space) (hNb : IsOpen Nb) (hNbfr : Rc.space \ Ω ⊆ Nb)
    (hNbA : Rc.space ∩ Nb ⊆ Ac.space)
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite)
    (hκ : 0 < κ) (hδ : 0 < δ) (hε : 0 < ε) (hτ₀ : 0 < τ₀)
    (hlinear : ∀ s ∈ R.faces,
      ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
        EqOn (fun x => ecf i₀ (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    (hcert : ∀ g : EuclideanSpace ℝ (Fin 2) → M, (∀ x ∈ D.domain, dist (g x) (D x) < δ) →
      StarInj T g → UniformInjectivityScale D.domain g κ ∧
        ∀ y, (D.domain ∩ g ⁻¹' {y}).encard ≤ 2)
    (hconv : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ecf i₀ (D x)) < ε → z ∈ ⇑(ecf i₀) '' V ∧ dist ((ecf i₀).symm z) (D x) < δ)
    (hactive : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ecf i₀ (D x)) < ε → (ecf i₀).symm z ∈ closure W → x ∈ Rc.space \ Ac.space)
    (hKcpt : IsCompact Kt) (hKV : Kt ⊆ V) (hDKt : ⇑D '' Rc.space ⊆ interior Kt)
    (hwp : HasWallProductBlocks (⇑D) D.domain ecf ℓf Eb BdM C Q ρ Z η) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ₀ ∧
      ∀ (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
        (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
        AdmissibleVertexMap D (ecf i₀) (ℓf i₀) Lc Ac R Bv φ τ →
        IsPiecewiseAffineOn (simplicialMap R φ) Rc.space →
        (∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ecf i₀ (D x)) < ε) →
        EqOn (simplicialMap R φ) (fun x => ecf i₀ (D x)) Ac.space →
        (∀ σ ∈ R.faces, (∃ v ∈ σ, v ∈ Ac.space) →
          Disjoint (simplicialMap R φ '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))))
            (⇑(ecf i₀) '' closure W)) →
        MapsTo (simplicialMap R φ) Rc.space (⇑(ecf i₀) '' V) →
        regionGluedMap D (ecf i₀) R φ Rc '' Rc.space ⊆ Kt →
        StarInj T (regionGluedMap D (ecf i₀) R φ Rc) →
        HasWallProductBlocks (regionGluedMap D (ecf i₀) R φ Rc) D.domain ecf ℓf Eb BdM C
          Q ρ Z (η / 2) := by
  classical
  let _ := hfiber
  let _ := hWV
  let _ := hRfin
  let _ := hΩcover
  let _ := hε
  let _ := hactive
  let _ := hVopen
  obtain ⟨hη, N, m, j, A, r, tlo, SA, SB, a, b, La, Lb, hNo, hZN, hcov, hEb, hblk⟩ := hwp
  obtain ⟨N', hN'o, hZN', hclN'⟩ := normal_exists_closure_subset hZclosed hNo hZN
  have : Finite R.faces := hRsfin.to_subtype
  have hRsp : R.space = Rc.space := hsub.space_eq
  have hRcomp : IsCompact Rc.space := hRsp ▸ (isPolyhedron_space R).isCompact
  have hKcΩ : closure (Rc.space \ Ac.space) ⊆ Ω :=
    closure_sdiff_subset_of_frontier_cover hRcomp.isClosed hNb hNbfr hNbA
  have hS : IsCompact D.domain := D.domainData.isPolyhedron.isCompact
  have hVs : V ⊆ (ecf i₀).source := subset_closure.trans hVec
  have hsrc : ∀ x ∈ Rc.space, D x ∈ (ecf i₀).source := fun x hx => hVs (hRV hx)
  have hlin' : ∀ x ∈ Rc.space, simplicialMap R (fun v => ecf i₀ (D v)) x = ecf i₀ (D x) :=
    fun x hx => simplicialMap_eq_of_affine_faces R hlinear (hRsp ▸ hx)
  have hKtE : Kt ⊆ interior (Eb i₀) := hKV.trans (subset_closure.trans hVE)
  have hK₀ : IsCompact (doublePointSet (⇑D) D.domain ∩ closure N') :=
    (D.isCompact_doublePointSet hloc).inter_right isClosed_closure
  have hmem : ∀ y ∈ doublePointSet (⇑D) D.domain ∩ closure N',
      ∃ i, y ∈ innerChartBlock (ecf (j i)) (A i) (r i) (tlo i) :=
    fun y hy => mem_iUnion.mp (hcov ⟨hy.1, hclN' hy.2⟩)
  choose k A' r' tlo' O hOo hyO hOs hOin hOE ε₀ hε₀ lam₀ hlam₀ hmain using
    fun (y : M) (hy : y ∈ doublePointSet (⇑D) D.domain ∩ closure N') =>
      (hblk (Classical.choose (hmem y hy))).exists_persistent_wallProductBlock hsys
        (hEb _) hy.1 (Classical.choose_spec (hmem y hy)) hmapC hKcpt.isClosed hKtE hΩ
        isClosed_closure hKcΩ
  obtain ⟨t, ht⟩ := hK₀.elim_finite_subcover
    (fun p : ↥(doublePointSet (⇑D) D.domain ∩ closure N') => O p p.2)
    (fun p => hOo p p.2) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hyO y hy⟩)
  have hOu : IsOpen (⋃ p ∈ t, O p p.2) := isOpen_biUnion fun p _ => hOo p p.2
  obtain ⟨m₀, hm₀, hΦ⟩ :=
    exists_pos_doublePointSet_inter_subset hS D.continuousOn hκ isClosed_closure hOu ht
  obtain ⟨e₁, he₁, he₁le⟩ :=
    Finset.exists_pos_forall_le_of_pos t (fun p => ε₀ p p.2) fun p _ => hε₀ p p.2
  obtain ⟨e₂, he₂, he₂le⟩ :=
    Finset.exists_pos_forall_le_of_pos t (fun p => lam₀ p p.2) fun p _ => hlam₀ p p.2
  obtain ⟨Vs, Λ, hΛ, -, hdisp⟩ := exists_vertex_displacement_lipschitz R hRsfin
  have hK₁ : IsCompact (⇑(ecf i₀) '' (⇑D '' Rc.space)) :=
    (hRcomp.image_of_continuousOn (D.continuousOn.mono hRdom)).image_of_continuousOn
      ((ecf i₀).continuousOn.mono fun _ ⟨x, hx, hxy⟩ => hxy ▸ hsrc x hx)
  have hK₁t : ⇑(ecf i₀) '' (⇑D '' Rc.space) ⊆ (ecf i₀).target := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (ecf i₀).map_source (hsrc x hx)
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ := OpenPartialHomeomorph.exists_pos_dist_symm_lt (ecf i₀) hK₁ hK₁t hm₀
  have hΛ1 : 0 < Λ + 1 := by linarith
  refine ⟨min (min τ₀ e₁) (min (e₂ / (Λ + 1)) τ₁),
    lt_min (lt_min hτ₀ he₁) (lt_min (div_pos he₂ hΛ1) hτ₁),
    (min_le_left _ _).trans (min_le_left _ _),
    fun Bv φ hadm _ hdistε hEqA _ hmaps hKimg hstar => ?_⟩
  set τ := min (min τ₀ e₁) (min (e₂ / (Λ + 1)) τ₁) with hτdef
  have hτe₁ : τ ≤ e₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hτe₂ : τ ≤ e₂ / (Λ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hττ₁ : τ ≤ τ₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hclose : ∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ecf i₀ (D x)) < τ := by
    intro x hx
    rw [← hlin' x hx]
    exact dist_simplicialMap_lt_of_dist_vertices_lt R hadm.2.2.1 (hRsp ▸ hx)
  have hgRc : ∀ x ∈ Rc.space, regionGluedMap D (ecf i₀) R φ Rc x ∈ V ∧
      ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x) = simplicialMap R φ x := fun x hx =>
    regionGluedMap_chart_of_mem D (ecf i₀) hVs R Rc φ hmaps hx
  have hgout : ∀ x ∉ Rc.space, regionGluedMap D (ecf i₀) R φ Rc x = D x := fun x hx =>
    regionGluedMap_of_notMem D (ecf i₀) R Rc φ hx
  have hgδ : ∀ x ∈ D.domain, dist (regionGluedMap D (ecf i₀) R φ Rc x) (D x) < δ := by
    intro x _
    by_cases hxR : x ∈ Rc.space
    · rw [regionGluedMap_of_mem D (ecf i₀) R φ hxR]
      exact (hconv x hxR _ (hdistε x hxR)).2
    · rw [hgout x hxR, dist_self]
      exact hδ
  have huis := (hcert _ hgδ hstar).1
  have hgm : ∀ x ∈ D.domain, dist (regionGluedMap D (ecf i₀) R φ Rc x) (D x) < m₀ := by
    intro x _
    by_cases hxR : x ∈ Rc.space
    · have hk : ecf i₀ (D x) ∈ ⇑(ecf i₀) '' (⇑D '' Rc.space) :=
        mem_image_of_mem _ (mem_image_of_mem D hxR)
      have h1 := (hτ₁' _ hk _ ((hclose x hxR).trans_le hττ₁)).2
      rw [regionGluedMap_of_mem D (ecf i₀) R φ hxR]
      rwa [(ecf i₀).left_inv (hsrc x hxR)] at h1
    · rw [hgout x hxR, dist_self]
      exact hm₀
  have hDP := hΦ _ hgm huis
  obtain ⟨δφ, lam, hδpl, hδL, hlamΛ, hδeq⟩ := hdisp φ (fun v => ecf i₀ (D v)) τ hadm.2.2.1
  have hΛτ : Λ * τ ≤ e₂ := by
    have h2 : Λ * τ ≤ Λ * (e₂ / (Λ + 1)) := mul_le_mul_of_nonneg_left hτe₂ hΛ
    have h3 : Λ * (e₂ / (Λ + 1)) ≤ e₂ := by
      rw [mul_div_assoc', div_le_iff₀ hΛ1]
      nlinarith
    linarith
  have hlam : ∀ p ∈ t, (lam : ℝ) ≤ lam₀ p p.2 := fun p hp =>
    hlamΛ.trans (hΛτ.trans (he₂le p hp))
  have hgK : ∀ x ∈ D.domain, x ∉ closure (Rc.space \ Ac.space) →
      regionGluedMap D (ecf i₀) R φ Rc x = D x := by
    intro x _ hxK
    by_cases hxR : x ∈ Rc.space
    · have hxA : x ∈ Ac.space := by
        by_contra hxA
        exact hxK (subset_closure ⟨hxR, hxA⟩)
      have h1 : simplicialMap R φ x = ecf i₀ (D x) := hEqA hxA
      rw [regionGluedMap_of_mem D (ecf i₀) R φ hxR, h1, (ecf i₀).left_inv (hsrc x hxR)]
    · exact hgout x hxR
  have hgΩ : ∀ x ∈ D.domain, x ∈ Ω → regionGluedMap D (ecf i₀) R φ Rc x ∈ (ecf i₀).source ∧
      ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x) = ecf i₀ (D x) + δφ x := by
    intro x hxD hxΩ
    have hxR : x ∈ Rc.space := hΩR ⟨hxD, hxΩ⟩
    obtain ⟨hgV, hgeq⟩ := hgRc x hxR
    refine ⟨hVs hgV, ?_⟩
    rw [hgeq, hδeq x (hRsp ▸ hxR), hlin' x hxR, add_sub_cancel]
  have hG1 : ∀ x ∈ D.domain, regionGluedMap D (ecf i₀) R φ Rc x ∈ (ecf i₀).source →
      D x ∈ (ecf i₀).source ∧
        ‖ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x) - ecf i₀ (D x)‖ ≤ e₁ := by
    intro x _ hgs
    by_cases hxR : x ∈ Rc.space
    · refine ⟨hsrc x hxR, ?_⟩
      rw [(hgRc x hxR).2, ← dist_eq_norm]
      exact (hclose x hxR).le.trans hτe₁
    · rw [hgout x hxR] at hgs ⊢
      refine ⟨hgs, ?_⟩
      rw [sub_self, norm_zero]
      exact he₁.le
  obtain ⟨hℓ0, hℓL⟩ := hadm.normal_simplicialMap_clauses hproper hmapC hVs (hsys.chartC i₀)
    (hsys.chartBd i₀) hsub hlinear hRdom hRV hLspace
  have hg4 : ∀ x ∈ D.domain, regionGluedMap D (ecf i₀) R φ Rc x ∈ (ecf i₀).source →
      0 ≤ ℓf i₀ (ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x)) ∧
        (x ∈ frontier D.domain ↔ ℓf i₀ (ecf i₀ (regionGluedMap D (ecf i₀) R φ Rc x)) = 0) := by
    intro x hxD hgs
    by_cases hxR : x ∈ Rc.space
    · rw [(hgRc x hxR).2]
      refine ⟨hℓ0 x hxR, ?_⟩
      rw [hℓL x hxR, hLspace]
      exact ⟨fun h => ⟨hxR, h⟩, fun h => h.2⟩
    · rw [hgout x hxR] at hgs ⊢
      refine ⟨(hsys.chartC i₀ _ hgs).mp (hmapC hxD), ?_⟩
      rw [← hsys.chartBd i₀ _ hgs]
      constructor
      · intro hfr
        have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := by
          rw [hproper]
          exact hfr
        exact hmem.2
      · intro hB
        have hmem : x ∈ D.domain ∩ ⇑D ⁻¹' BdM := ⟨hxD, hB⟩
        rw [hproper] at hmem
        exact hmem
  have hgKt : ∀ x ∈ D.domain, regionGluedMap D (ecf i₀) R φ Rc x ∉ Kt ∨ D x ∉ Kt →
      regionGluedMap D (ecf i₀) R φ Rc x = D x := by
    intro x _ hx
    by_cases hxR : x ∈ Rc.space
    · exfalso
      rcases hx with hx | hx
      · exact hx (hKimg (mem_image_of_mem _ hxR))
      · exact hx (interior_subset (hDKt (mem_image_of_mem D hxR)))
    · exact hgout x hxR
  have hgC : ∀ x ∈ D.domain, regionGluedMap D (ecf i₀) R φ Rc x ∈ C := by
    intro x hx
    by_cases hxR : x ∈ Rc.space
    · have hgs : regionGluedMap D (ecf i₀) R φ Rc x ∈ (ecf i₀).source := hVs (hgRc x hxR).1
      exact (hsys.chartC i₀ _ hgs).mpr (hg4 x hx hgs).1
    · rw [hgout x hxR]
      exact hmapC hx
  have hblocks : ∀ p ∈ t, ∃ (SA' SB' : Set (EuclideanSpace ℝ (Fin 2))) (a' b' : ℝ × ℝ → ℝ)
      (La' Lb' : ℝ), WallProductBlock (regionGluedMap D (ecf i₀) R φ Rc) D.domain
        (ecf (k p p.2)) (ℓf (k p p.2)) BdM C Q ρ (A' p p.2) (r' p p.2) (tlo' p p.2) SA' SB' a' b'
        La' Lb' (η / 2) := fun p hp =>
    hmain p p.2 _ δφ lam (hlam p hp) hδpl hδL hgKt
      (fun x hx hgs => ⟨(hG1 x hx hgs).1, (hG1 x hx hgs).2.trans (he₁le p hp)⟩) hgΩ hgK hg4
  choose! SA' SB' a' b' La' Lb' hblk' using hblocks
  refine hasWallProductBlocks_of_finset (half_pos hη) hN'o hZN' t (fun p => k p p.2)
    (fun p => A' p p.2) (fun p => r' p p.2) (fun p => tlo' p p.2) SA' SB' a' b' La' Lb' ?_
    (fun p _ => hOE p p.2) hblk'
  intro y hy
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (hDP ⟨hy.1, subset_closure hy.2⟩)
  refine mem_iUnion₂.mpr ⟨p, hp, hOin p p.2 y hyp ?_⟩
  obtain ⟨⟨x, hx, -, -, -, hgx, -⟩, -⟩ := hy
  have hys : y ∈ (ecf (k p p.2)).source := hOs p p.2 hyp
  rw [← hgx] at hys ⊢
  exact (hsys.chartC _ _ hys).mp (hgC x hx)

end MetricAmbient



section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

open Classical in
theorem wallProductBlocks_of_wallGenericity (D : FiniteSurfaceMap M) {BdM C W V Kt : Set M}
    {ι : Type} (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)}
    {ε κ : ℝ} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    (hfiber : ∀ y, (D.domain ∩ ⇑D ⁻¹' {y}).encard ≤ 2)
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) (hκ : 0 < κ)
    (hVopen : IsOpen V) (hVec : closure V ⊆ (ecf i₀).source) (hWV : closure W ⊆ V)
    (hWE : closure W ⊆ interior (Eb i₀))
    (Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hRfin : Rc.faces.Finite) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite) (hε : 0 < ε)
    (hBvL : ∀ v ∈ R.vertices, v ∈ Bv ↔ v ∈ Lc.space)
    (hsmall : ∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ecf i₀ (D x)) < ε)
    (hpnonneg : ∀ x ∈ Rc.space, 0 ≤ ℓf i₀ (simplicialMap R φ x))
    (hpzero : ∀ x ∈ Rc.space, ℓf i₀ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space)
    (hfrozen : EqOn (simplicialMap R φ) (fun x => ecf i₀ (D x)) Ac.space)
    (hmaps : MapsTo (simplicialMap R φ) Rc.space (⇑(ecf i₀) '' V))
    (hD'K : regionGluedMap D (ecf i₀) R φ Rc '' Rc.space ⊆ Kt) (hKV : Kt ⊆ V)
    (hinj' : UniformInjectivityScale D.domain (regionGluedMap D (ecf i₀) R φ Rc) κ)
    (hgcont : ContinuousOn (regionGluedMap D (ecf i₀) R φ Rc) D.domain)
    (hgfiber : ∀ y,
      (D.domain ∩ regionGluedMap D (ecf i₀) R φ Rc ⁻¹' {y}).encard ≤ 2)
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker (ℓf i₀)) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (hfree : ∀ y ∈ closure W,
      FreeSourceGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain y)
    (hgenskel : ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      FreeSourceGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain y →
        y ∉ wallSystemSkeleton Q ρ)
    (hgenfold : ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      IsFreeDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
        ∀ σ ∈ R.faces, σ.card ≤ 2 →
          y ∈ regionGluedMap D (ecf i₀) R φ Rc ''
              (Rc.space ∩ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
            ∀ w ∈ wallSystemWalls Q, y ∉ wallSystemCell ρ w)
    (hgencross : ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      IsFreeInteriorDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
        ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
          ∃ cm ∈ wallSystemCells Q, ∃ cp ∈ wallSystemCells Q, cm ≠ cp ∧
            y ∈ wallSystemCell ρ cm ∧ y ∈ wallSystemCell ρ cp ∧
            ∀ U ∈ 𝓝 y,
              (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                wallSystemCellInt ρ cm).Nonempty ∧
              (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                wallSystemCellInt ρ cp).Nonempty) :
    ∃ η' : ℝ, 0 < η' ∧
      HasWallProductBlocks (regionGluedMap D (ecf i₀) R φ Rc) D.domain ecf ℓf Eb BdM C
        Q ρ (closure W) η' := by
  let _ := hfiber
  let _ := hproper
  let _ := hVopen
  let _ := hWV
  let _ := hRfin
  let _ := hRV
  let _ := hε
  let _ := hsmall
  let _ := hfrozen
  let _ := hD'K
  let _ := hKV
  set g := regionGluedMap D (ecf i₀) R φ Rc with hgdef
  set S := D.domain with hSdef
  set ec := ecf i₀ with hecdef
  set ℓ := ℓf i₀ with hℓdef
  have hS : IsCompact S := D.domainData.isPolyhedron.isCompact
  have hSball : closure (interior S) = S := D.domainData.closure_interior
  have hRS : Rc.space ⊆ S := hRdom
  have hgR : ∀ z ∈ Rc.space, g z ∈ ec.source ∧ ec (g z) = simplicialMap R φ z := by
    intro z hz
    obtain ⟨v, hvV, hv⟩ := hmaps hz
    have hvs : v ∈ ec.source := hVec (subset_closure hvV)
    have ht : simplicialMap R φ z ∈ ec.target := hv ▸ ec.map_source hvs
    rw [hgdef, regionGluedMap_of_mem D ec R φ hz]
    exact ⟨ec.map_target ht, ec.right_inv ht⟩
  have hgC : MapsTo g S C := by
    intro x hx
    by_cases hxR : x ∈ Rc.space
    · obtain ⟨hs, he⟩ := hgR x hxR
      exact (hsys.chartC i₀ (g x) hs).mpr (by rw [he]; exact hpnonneg x hxR)
    · have hgx : g x = D x := by
        rw [hgdef]
        simp only [regionGluedMap, if_neg hxR]
      rw [hgx]
      exact hmapC hx
  have hpinj : ∀ x ∈ Rc.space, ∀ z ∈ Rc.space, dist x z < κ →
      simplicialMap R φ x = simplicialMap R φ z → x = z := by
    intro x hx z hz hd hp
    refine hinj' x (hRS hx) z (hRS hz) hd ?_
    rw [hgdef, regionGluedMap_of_mem D ec R φ hx, regionGluedMap_of_mem D ec R φ hz, hp]
  have hint3 : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces → σ.card = 3 →
      interior (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) = openSimplex σ :=
    fun hσ h3 => interior_convexHull_eq_openSimplex (R.indep hσ)
      (by rw [h3, finrank_euclideanSpace_fin])
  have key : ∀ y ∈ doublePointSet g S ∩ closure W,
      ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ)
        (SA SB : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ × ℝ → ℝ) (La Lb : ℝ),
        WallProductBlock g S ec ℓ BdM C Q ρ A r tlo SA SB a b La Lb 1 ∧
          chartBlock ec A r tlo ⊆ Eb i₀ ∧ A (ec y) = 0 ∧
            (tlo = -r ∨ (tlo = 0 ∧ ∀ q, (A q).2.2 = ℓ q)) := by
    rintro y ⟨hyd, hyW⟩
    obtain ⟨x₁, hx₁S, x₂, hx₂S, hne, hgx₁, hgx₂⟩ := hyd
    have hfib : ∀ x ∈ S, g x = y → x = x₁ ∨ x = x₂ := fun x hx hgx =>
      eq_or_eq_of_encard_le_two (hgfiber y) ⟨hx₁S, hgx₁⟩ ⟨hx₂S, hgx₂⟩ ⟨hx, hgx⟩ hne
    have hfr := hfree y hyW
    have hG₁ := hfr x₁ ⟨hx₁S, hgx₁⟩
    have hG₂ := hfr x₂ ⟨hx₂S, hgx₂⟩
    have hx₁R : x₁ ∈ R.space := mem_of_mem_nhdsWithin hx₁S hG₁.1
    have hx₂R : x₂ ∈ R.space := mem_of_mem_nhdsWithin hx₂S hG₂.1
    have hRx₁ : x₁ ∈ Rc.space := hsub.space_eq ▸ hx₁R
    have hRx₂ : x₂ ∈ Rc.space := hsub.space_eq ▸ hx₂R
    have hσ₁ := carrierFace_mem hx₁R
    have hσ₂ := carrierFace_mem hx₂R
    have hx₁o := mem_openSimplex_carrierFace hx₁R
    have hx₂o := mem_openSimplex_carrierFace hx₂R
    have hfr₁ := hG₁.2 _ hσ₁ (mem_convexHull_carrierFace hx₁R)
    have hfr₂ := hG₂.2 _ hσ₂ (mem_convexHull_carrierFace hx₂R)
    have hpeq : simplicialMap R φ x₁ = simplicialMap R φ x₂ := by
      rw [← (hgR x₁ hRx₁).2, ← (hgR x₂ hRx₂).2, hgx₁, hgx₂]
    have hyd : y ∈ doublePointSet g S := ⟨x₁, hx₁S, x₂, hx₂S, hne, hgx₁, hgx₂⟩
    obtain ⟨hdisj, hcases⟩ := faces_cases_of_simplicialMap_eq (hsys.normalNe i₀) hsub hRdom
      hLspace hBvL hpzero hguard hκ hpinj hσ₁ hσ₂ hfr₁ hfr₂ hx₁o hx₂o hne hpeq
    have hyskel : y ∉ wallSystemSkeleton Q ρ := hgenskel y hyd hfr
    have hyE : y ∈ interior (Eb i₀) := hWE hyW
    have hyB_of : ∀ {x : EuclideanSpace ℝ (Fin 2)} {σ : Finset (EuclideanSpace ℝ (Fin 2))},
        σ ∈ R.faces → σ.card = 3 → x ∈ openSimplex σ → x ∈ Rc.space → g x = y → y ∉ BdM := by
      intro x σ hσ h3 hx hxR hgx hyB
      have hxint : x ∈ interior S :=
        interior_mono (fun z hz => hRS (hsub.space_eq ▸ R.convexHull_subset_space hσ hz))
          (by rw [hint3 hσ h3]; exact hx)
      have h0 : ℓ (ec y) = 0 := (hsys.chartBd i₀ y (hgx ▸ (hgR x hxR).1)).mp hyB
      rw [← hgx, (hgR x hxR).2] at h0
      have hL := (hpzero x hxR).mp h0
      rw [hLspace] at hL
      exact hL.2.2 hxint
    rcases hcases with ⟨h3₁, h3₂⟩ | ⟨h2₁, h3₂⟩ | ⟨h3₁, h2₂⟩ | ⟨h2₁, h2₂, hB⟩
    · have hyB := hyB_of hσ₁ h3₁ hx₁o hRx₁ hgx₁
      have hinter : IsFreeInteriorDoubleGerm R Ac g S BdM y := by
        refine ⟨⟨hyB, hfr⟩, fun x hx => ?_⟩
        rcases hfib x hx.1 hx.2 with rfl | rfl
        · exact ⟨_, hσ₁, h3₁, by rw [hint3 hσ₁ h3₁]; exact hx₁o⟩
        · exact ⟨_, hσ₂, h3₂, by rw [hint3 hσ₂ h3₂]; exact hx₂o⟩
      exact exists_wallProductBlock_of_triangle_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hsub hRS
        hLspace hBvL hpzero hguard hgR hne hgx₁ hgx₂ hfib hσ₁ hσ₂ h3₁ h3₂ hdisj hfr₁ hfr₂ hx₁o
        hx₂o hyE hyskel (hgencross y hyd hinter)
    · have hyB := hyB_of hσ₂ h3₂ hx₂o hRx₂ hgx₂
      have hnowall := hgenfold y hyd ⟨hyB, hfr⟩ _ hσ₁ h2₁.le
        ⟨x₁, ⟨hRx₁, mem_convexHull_carrierFace hx₁R⟩, hgx₁⟩
      exact exists_wallProductBlock_of_edge_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hsub hRsfin
        hRS hLspace hBvL hpzero hguard hgR hne hgx₁ hgx₂ hfib hG₁.1 hG₁.2 hσ₁ hσ₂ h2₁ h3₂ hdisj
        hfr₂ hx₁o hx₂o hyE hnowall
    · have hyB := hyB_of hσ₁ h3₁ hx₁o hRx₁ hgx₁
      have hnowall := hgenfold y hyd ⟨hyB, hfr⟩ _ hσ₂ h2₂.le
        ⟨x₂, ⟨hRx₂, mem_convexHull_carrierFace hx₂R⟩, hgx₂⟩
      exact exists_wallProductBlock_of_edge_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hsub hRsfin
        hRS hLspace hBvL hpzero hguard hgR hne.symm hgx₂ hgx₁
        (fun x hx hgx => (hfib x hx hgx).symm) hG₂.1 hG₂.2 hσ₂ hσ₁ h2₂ h3₁ hdisj.symm hfr₁ hx₂o
        hx₁o hyE hnowall
    · exact exists_wallProductBlock_of_boundary_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hgC
        hSball hsub hRsfin hRS hLspace hBvL hpzero hguard hgR hne hgx₁ hgx₂ hfib hG₁.1 hG₂.1 hG₁.2
        hG₂.2 hσ₁ hσ₂ h2₁ h2₂ hdisj hB hx₁o hx₂o hyE hyskel
  have hloc : IsLocallyInjective (S.domRestrict g) := by
    intro x
    refine ⟨ball x (κ / 2), isOpen_ball, mem_ball_self (half_pos hκ), ?_⟩
    intro x₁ hx₁ x₂ hx₂ heq
    apply Subtype.ext
    refine hinj' x₁ x₁.2 x₂ x₂.2 ?_ heq
    have h1 : dist x₁ x₂ < κ := by
      calc dist x₁ x₂ ≤ dist x₁ x + dist x x₂ := dist_triangle _ _ _
        _ < κ / 2 + κ / 2 := by
          rw [dist_comm x x₂]
          exact add_lt_add (mem_ball.mp hx₁) (mem_ball.mp hx₂)
        _ = κ := by ring
    exact h1
  have hDPc : IsCompact (doublePointSet g S) :=
    isCompact_doublePointSet_of_isLocallyInjective hS hgcont hloc
  have hK : IsCompact (doublePointSet g S ∩ closure W) := hDPc.inter_right isClosed_closure
  have key' : ∀ y : ↥(doublePointSet g S ∩ closure W),
      ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ)
        (SA SB : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ × ℝ → ℝ) (La Lb : ℝ),
        WallProductBlock g S ec ℓ BdM C Q ρ A r tlo SA SB a b La Lb 1 ∧
          chartBlock ec A r tlo ⊆ Eb i₀ ∧
          (y : M) ∈ ec.source ∩ (fun z => A (ec z)) ⁻¹'
            {w | |w.1| < r / 2 ∧ |w.2.1| < r / 2 ∧ |w.2.2| < r / 2} ∧
          (tlo = -r ∨ (tlo = 0 ∧ ∀ q, (A q).2.2 = ℓ q)) := by
    rintro ⟨y, hy⟩
    obtain ⟨A, r, tlo, SA, SB, a, b, La, Lb, hwp, hEb, hA0, htlo⟩ := key y hy
    have hr : 0 < r := hwp.1.1
    have hysrc : y ∈ ec.source :=
      hsys.layerSource i₀ (hsys.layerSubset i₀ (interior_subset (hWE hy.2)))
    refine ⟨A, r, tlo, SA, SB, a, b, La, Lb, hwp, hEb, ⟨hysrc, ?_⟩, htlo⟩
    change |(A (ec y)).1| < r / 2 ∧ |(A (ec y)).2.1| < r / 2 ∧ |(A (ec y)).2.2| < r / 2
    rw [hA0]
    simp only [Prod.fst_zero, Prod.snd_zero, abs_zero]
    exact ⟨half_pos hr, half_pos hr, half_pos hr⟩
  choose A r tlo SA SB a b La Lb hwp hEb hmem htlo using key'
  let Wy : ↥(doublePointSet g S ∩ closure W) → Set M := fun y => ec.source ∩
    (fun z => A y (ec z)) ⁻¹' {w | |w.1| < r y / 2 ∧ |w.2.1| < r y / 2 ∧ |w.2.2| < r y / 2}
  have hWo : ∀ y, IsOpen (Wy y) := by
    intro y
    have hc : ContinuousOn (fun z => A y (ec z)) ec.source :=
      (A y).toAffineMap.continuous_of_finiteDimensional.comp_continuousOn ec.continuousOn
    exact hc.isOpen_inter_preimage ec.open_source
      ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_abs.comp continuous_snd.fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd.snd) continuous_const)))
  have hWin : ∀ y, ∀ z ∈ doublePointSet g S ∩ Wy y,
      z ∈ innerChartBlock ec (A y) (r y) (tlo y) := by
    intro y z ⟨hzd, hzs, hz1, hz2, hz3⟩
    refine ⟨hzs, ?_⟩
    change |(A y (ec z)).1| ≤ r y / 2 ∧ |(A y (ec z)).2.1| ≤ r y / 2 ∧
      tlo y / 2 ≤ (A y (ec z)).2.2 ∧ (A y (ec z)).2.2 ≤ r y / 2
    rw [abs_lt] at hz3
    refine ⟨hz1.le, hz2.le, ?_, hz3.2.le⟩
    rcases htlo y with ht | ⟨ht, hAℓ⟩
    · rw [ht]
      linarith [hz3.1]
    · rw [ht, zero_div, hAℓ]
      obtain ⟨x, hx, -, -, -, hgx, -⟩ := hzd
      have hzC : z ∈ C := hgx ▸ hgC hx
      exact (hsys.chartC i₀ z hzs).mp hzC
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Wy hWo fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hmem _⟩
  let p : Fin t.card → ↥(doublePointSet g S ∩ closure W) := fun i => (t.equivFin.symm i : ↥t)
  refine ⟨1, one_pos, one_pos, (⋃ y ∈ t, Wy y) ∪ (doublePointSet g S)ᶜ, t.card, fun _ => i₀,
    fun i => A (p i), fun i => r (p i), fun i => tlo (p i), fun i => SA (p i), fun i => SB (p i),
    fun i => a (p i), fun i => b (p i), fun i => La (p i), fun i => Lb (p i),
    (isOpen_biUnion fun y _ => hWo y).union hDPc.isClosed.isOpen_compl, ?_, ?_,
    fun i => hEb (p i), fun i => hwp (p i)⟩
  · intro z hz
    by_cases hzd : z ∈ doublePointSet g S
    · exact Or.inl (ht ⟨hzd, hz⟩)
    · exact Or.inr hzd
  · rintro z ⟨hzd, hzN | hzc⟩
    · obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp hzN
      refine mem_iUnion.mpr ⟨t.equivFin ⟨y, hyt⟩, ?_⟩
      have hp : p (t.equivFin ⟨y, hyt⟩) = y := by
        change ((t.equivFin.symm (t.equivFin ⟨y, hyt⟩) : ↥t) :
          ↥(doublePointSet g S ∩ closure W)) = y
        rw [Equiv.symm_apply_apply]
      change z ∈ innerChartBlock ec (A (p (t.equivFin ⟨y, hyt⟩)))
        (r (p (t.equivFin ⟨y, hyt⟩))) (tlo (p (t.equivFin ⟨y, hyt⟩)))
      rw [hp]
      exact hWin y z ⟨hzd, hzy⟩
    · exact absurd hzd hzc

end MetricAmbient


end RauzyN4.AnnularNormalization

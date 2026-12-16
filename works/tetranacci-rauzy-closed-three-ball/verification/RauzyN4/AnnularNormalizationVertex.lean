import RauzyN4.FiniteSurfaceMap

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

open Classical in
noncomputable def regionGluedMap (D : FiniteSurfaceMap M)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (Rs : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) → M :=
  fun x => if x ∈ Rc.space then ec.symm (simplicialMap Rs φ x) else D x

end MetricAmbient



section Glued

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem regionGluedMap_of_mem (D : FiniteSurfaceMap M)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (Rs : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    {Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Rc.space) :
    regionGluedMap D ec Rs φ Rc x = ec.symm (simplicialMap Rs φ x) := by
  classical
  simp only [regionGluedMap, if_pos hx]

end Glued



section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

def AdmissibleVertexMap (D : FiniteSurfaceMap M)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    (Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) : Prop :=
  (Bv : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices ∧
    (∀ v ∈ R.vertices, v ∈ Bv ↔ v ∈ Lc.space) ∧
    (∀ v ∈ R.vertices, dist (φ v) (ec (D v)) < τ) ∧
    (∀ v ∈ R.vertices, v ∈ Ac.space → φ v = ec (D v)) ∧
    (∀ v ∈ R.vertices, v ∈ Bv → ℓ (φ v) = 0) ∧
    ∀ v ∈ R.vertices, v ∉ Bv → 0 < ℓ (φ v)

theorem AdmissibleVertexMap.mono {D : FiniteSurfaceMap M}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    {Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {τ τ' : ℝ}
    (h : AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ) (hle : τ ≤ τ') :
    AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ' :=
  ⟨h.1, h.2.1, fun v hv => lt_of_lt_of_le (h.2.2.1 v hv) hle, h.2.2.2⟩

open Classical in
theorem exists_admissibleVertexMap_of_adaptedChart (D : FiniteSurfaceMap M) {BdM C V : Set M}
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hVec : V ⊆ ec.source)
    (hCchart : ∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x))
    (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)
    (Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hRsfin : R.faces.Finite) (hsub : IsSubdivision R Rc)
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain) {τ : ℝ} (hτ : 0 < τ) :
    ∃ Bv : Finset (EuclideanSpace ℝ (Fin 2)),
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv (fun v => ec (D v)) τ := by
  classical
  have hvfin : R.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn hRsfin
  have hvR : ∀ v ∈ R.vertices, v ∈ Rc.space := by
    intro v hv
    rw [← hsub.space_eq]
    exact Geometry.SimplicialComplex.vertices_subset_space hv
  have hsrc : ∀ v ∈ R.vertices, D v ∈ ec.source := fun v hv => hVec (hRV (hvR v hv))
  have hmemBv : ∀ v, v ∈ hvfin.toFinset.filter (fun w => w ∈ Lc.space) ↔
      v ∈ R.vertices ∧ v ∈ Lc.space := by
    intro v
    simp [Finset.mem_filter, hvfin.mem_toFinset]
  refine ⟨hvfin.toFinset.filter fun w => w ∈ Lc.space, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ((hmemBv v).1 (Finset.mem_coe.mp hv)).1
  · exact fun v hv => ⟨fun h => ((hmemBv v).1 h).2, fun h => (hmemBv v).2 ⟨hv, h⟩⟩
  · intro v _
    simpa using hτ
  · exact fun _ _ _ => rfl
  · intro v hv hvB
    have hvL : v ∈ Lc.space := ((hmemBv v).1 hvB).2
    rw [hLspace] at hvL
    have hmem : v ∈ D.domain ∩ ⇑D ⁻¹' BdM := by
      rw [hproper]
      exact hvL.2
    exact (hBdchart (D v) (hsrc v hv)).1 hmem.2
  · intro v hv hvB
    have hvRc : v ∈ Rc.space := hvR v hv
    have hvL : v ∉ Lc.space := fun h => hvB ((hmemBv v).2 ⟨hv, h⟩)
    have hne : ℓ (ec (D v)) ≠ 0 := by
      intro h
      have hBd : D v ∈ BdM := (hBdchart (D v) (hsrc v hv)).2 h
      have hfr : v ∈ frontier D.domain := by
        rw [← hproper]
        exact ⟨hRdom hvRc, hBd⟩
      exact hvL (by rw [hLspace]; exact ⟨hvRc, hfr⟩)
    exact lt_of_le_of_ne ((hCchart (D v) (hsrc v hv)).1 (hmapC (hRdom hvRc))) (Ne.symm hne)

end Ambient



section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_isSubdivision_affine_injOn_closedStar_mesh (D : FiniteSurfaceMap M)
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hec : ec ∈ (plGroupoid 3).maximalAtlas M)
    (Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (hRfin : Rc.faces.Finite)
    (hRdom : Rc.space ⊆ D.domain) (hRsrc : Rc.space ⊆ ⇑D ⁻¹' ec.source) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)), IsSubdivision R Rc ∧
      R.faces.Finite ∧
      (∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
        EqOn (fun x => ec (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (∀ v ∈ R.vertices, InjOn (⇑D) (closedStar R v)) ∧
      ∀ s ∈ R.faces, ∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ y ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))),
          dist (ec (D x)) (ec (D y)) < θ := by
  have : Finite Rc.faces := hRfin.to_subtype
  have hPL : IsPiecewiseAffineOn (fun x => ec (D x)) Rc.space :=
    D.isPiecewiseAffineOn_chart_comp hec (isPolyhedron_space Rc) hRdom hRsrc
  obtain ⟨R₁, hR₁, hR₁fin, hR₁aff⟩ := hPL.exists_isSubdivision_affineOn_faces Rc
  have : Finite R₁.faces := hR₁fin.to_subtype
  have hRcc : IsCompact Rc.space := (isPolyhedron_space Rc).isCompact
  obtain ⟨β, hβ, hβ'⟩ := Metric.uniformContinuousOn_iff.mp
    (hRcc.uniformContinuousOn_of_continuous hPL.continuousOn) θ hθ
  have hO : ∀ x ∈ D.domain, ∃ O : Set (EuclideanSpace ℝ (Fin 2)), IsOpen O ∧ x ∈ O ∧
      InjOn (⇑D) (O ∩ D.domain) := by
    intro x hx
    obtain ⟨U, hU, hinj⟩ := hloc x hx
    obtain ⟨O, hOo, hxO, hOU⟩ := mem_nhdsWithin.mp hU
    exact ⟨O, hOo, hxO, hinj.mono hOU⟩
  choose O hOo hxO hOinj using hO
  let U : D.domain → Set (EuclideanSpace ℝ (Fin 2)) := fun p =>
    ball (p : EuclideanSpace ℝ (Fin 2)) (β / 2) ∩ O p p.2
  have hUo : ∀ p, IsOpen (((↑) : R₁.space → EuclideanSpace ℝ (Fin 2)) ⁻¹' U p) := fun p =>
    (isOpen_ball.inter (hOo p p.2)).preimage continuous_subtype_val
  have hcover : R₁.space ⊆ ⋃ p, U p := by
    intro x hx
    have hxD : x ∈ D.domain := hRdom (hR₁.space_eq ▸ hx)
    exact mem_iUnion.mpr ⟨⟨x, hxD⟩, mem_ball_self (half_pos hβ), hxO x hxD⟩
  obtain ⟨R, hR, hRfin', hRU⟩ := exists_isSubdivision_closedStars_subset_cover R₁ U hUo hcover
  have hRspace : R.space = Rc.space := hR.space_eq.trans hR₁.space_eq
  refine ⟨R, hR.trans hR₁, hRfin', ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, hst⟩ := hR.exists_face_subset hs
    obtain ⟨A, hA⟩ := hR₁aff t ht
    exact ⟨A, hA.mono hst⟩
  · intro v hv
    obtain ⟨p, hp⟩ := hRU {v} hv
    have hsub : closedStar R v ⊆ U p := fun y hy =>
      hp (mem_iUnion₂.mpr ⟨v, Finset.mem_singleton_self v, hy⟩)
    have hsub2 : closedStar R v ⊆ O p p.2 ∩ D.domain := fun y hy =>
      ⟨(hsub hy).2, hRdom (hRspace ▸ closedStar_subset_space R v hy)⟩
    exact (hOinj p p.2).mono hsub2
  · intro s hs x hx y hy
    obtain ⟨v, hv⟩ := R.nonempty_of_mem_faces hs
    obtain ⟨p, hp⟩ := hRU s hs
    have hcs : convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedStar R v :=
      fun z hz => mem_biUnion ⟨hs, subset_convexHull ℝ _ hv⟩ hz
    have hxU := hp (mem_iUnion₂.mpr ⟨v, hv, hcs hx⟩)
    have hyU := hp (mem_iUnion₂.mpr ⟨v, hv, hcs hy⟩)
    have hxy : dist x y < β := by
      have h1 := hxU.1
      have h2 := hyU.1
      rw [mem_ball] at h1 h2
      calc dist x y ≤ dist x (p : EuclideanSpace ℝ (Fin 2)) +
            dist y (p : EuclideanSpace ℝ (Fin 2)) := dist_triangle_right _ _ _
        _ < β / 2 + β / 2 := add_lt_add h1 h2
        _ = β := by ring
    have hxR : x ∈ Rc.space := hRspace ▸ R.convexHull_subset_space hs hx
    have hyR : y ∈ Rc.space := hRspace ▸ R.convexHull_subset_space hs hy
    exact hβ' x hxR y hyR hxy

theorem simplicialMap_eq_of_affine_faces {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → F}
    (hlinear : ∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] F,
      EqOn f A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ R.space) : simplicialMap R f x = f x := by
  obtain ⟨s, hs, hxs⟩ := R.mem_space_iff.mp hx
  obtain ⟨A, hA⟩ := hlinear s hs
  exact simplicialMap_eqOn_of_affineOn R f hs hA hxs

theorem regionGluedMap_chart_of_mem (D : FiniteSurfaceMap M) {V : Set M}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hVs : V ⊆ ec.source)
    (R Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hmaps : MapsTo (simplicialMap R φ) Rc.space (⇑ec '' V))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Rc.space) :
    regionGluedMap D ec R φ Rc x ∈ V ∧ ec (regionGluedMap D ec R φ Rc x) = simplicialMap R φ x := by
  rw [regionGluedMap_of_mem D ec R φ hx]
  obtain ⟨v, hv, hveq⟩ := hmaps hx
  rw [← hveq, ec.left_inv (hVs hv)]
  exact ⟨hv, rfl⟩

theorem regionGluedMap_of_notMem (D : FiniteSurfaceMap M)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (R Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Rc.space) : regionGluedMap D ec R φ Rc x = D x := by
  classical
  simp only [regionGluedMap, if_neg hx]

theorem admissibleVertexMap_region_clauses (D : FiniteSurfaceMap M) {BdM C V W K : Set M}
    {τ ε d₀ ρ : ℝ} (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hVs : V ⊆ ec.source)
    (hCchart : ∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x))
    (hBdchart : ∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)
    (Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hsub : IsSubdivision R Rc) (hRfin : R.faces.Finite)
    (hlinear : ∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      EqOn (fun x => ec (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    (hAR : Ac.faces ⊆ Rc.faces) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    (hd₀ : ∀ a ∈ Ac.space, ∀ w ∈ closure W, d₀ ≤ dist (ec (D a)) (ec w))
    (hmesh : ∀ s ∈ R.faces, ∀ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ y ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))),
        dist (ec (D x)) (ec (D y)) < d₀ / 2)
    (hτd : τ ≤ d₀ / 2) (hτε : τ ≤ ε)
    (hconvV : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < ε → z ∈ ⇑ec '' V)
    (hτρ : τ ≤ ρ) (hK : ec.symm '' cthickening ρ (⇑ec '' (⇑D '' Rc.space)) ⊆ K)
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hadm : AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ) :
    IsPiecewiseAffineOn (simplicialMap R φ) Rc.space ∧
      (∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ec (D x)) < τ) ∧
      EqOn (simplicialMap R φ) (fun x => ec (D x)) Ac.space ∧
      (∀ x ∈ Rc.space, 0 ≤ ℓ (simplicialMap R φ x)) ∧
      (∀ x ∈ Rc.space, ℓ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space) ∧
      (∀ σ ∈ R.faces, (∃ v ∈ σ, v ∈ Ac.space) →
        Disjoint (simplicialMap R φ '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))))
          (⇑ec '' closure W)) ∧
      MapsTo (simplicialMap R φ) Rc.space (⇑ec '' V) ∧
      regionGluedMap D ec R φ Rc '' Rc.space ⊆ K := by
  obtain ⟨-, hBvL, hdist, hfixA, hBv0, hBvpos⟩ := hadm
  have : Finite R.faces := hRfin.to_subtype
  have hRsp : R.space = Rc.space := hsub.space_eq
  have hvR : ∀ v ∈ R.vertices, v ∈ Rc.space := fun v hv =>
    hRsp ▸ R.convexHull_subset_space hv (subset_convexHull ℝ _ (Finset.mem_singleton_self v))
  have hsrc : ∀ x ∈ Rc.space, D x ∈ ec.source := fun x hx => hVs (hRV hx)
  have hlin' : ∀ x ∈ Rc.space, simplicialMap R (fun v => ec (D v)) x = ec (D x) := fun x hx =>
    simplicialMap_eq_of_affine_faces R hlinear (hRsp ▸ hx)
  have hclose : ∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ec (D x)) < τ := by
    intro x hx
    rw [← hlin' x hx]
    exact dist_simplicialMap_lt_of_dist_vertices_lt R hdist (hRsp ▸ hx)
  have hmaps : MapsTo (simplicialMap R φ) Rc.space (⇑ec '' V) := fun x hx =>
    hconvV x hx _ ((hclose x hx).trans_le hτε)
  have hfixed : EqOn (simplicialMap R φ) (fun x => ec (D x)) Ac.space := by
    intro x hx
    have hxR : x ∈ Rc.space := by
      obtain ⟨t, ht, hxt⟩ := Ac.mem_space_iff.mp hx
      exact Rc.convexHull_subset_space (hAR ht) hxt
    rw [hsub.simplicialMap_eqOn_of_eqOn_vertices hAR (ψ := fun v => ec (D v))
      (fun v hv hvA => hfixA v hv hvA) hx]
    exact hlin' x hxR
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
  refine ⟨?_, hclose, hfixed, ?_, ?_, ?_, hmaps, ?_⟩
  · rw [← hRsp]
    exact isPiecewiseAffineOn_simplicialMap R φ
  · intro x hx
    rw [linearMap_simplicialMap R φ ℓ x]
    exact simplicialMap_nonneg_of_nonneg_vertices R _ hℓφ0 (hRsp ▸ hx)
  · intro x hx
    rw [linearMap_simplicialMap R φ ℓ x, simplicialMap_eq_zero_iff_of_eq_zero_on_vertices R
      (ℓ ∘ φ) (fun v => ℓ (ec (D v))) hℓφ0 (fun v hv => hℓD0 v (hvR v hv)) hℓeq (hRsp ▸ hx)]
    have e : simplicialMap R (fun v => ℓ (ec (D v))) x = ℓ (ec (D x)) := by
      have h1 := linearMap_simplicialMap R (fun v => ec (D v)) ℓ x
      rw [hlin' x hx] at h1
      exact h1.symm
    rw [e]
    exact hℓD x hx
  · rintro σ hσ ⟨v, hvσ, hvA⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxσ, rfl⟩ ⟨w, hw, hwx⟩
    have hvhull : v ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ _ hvσ
    have hxR : x ∈ Rc.space := hRsp ▸ R.convexHull_subset_space hσ hxσ
    have h1 := hd₀ v hvA w hw
    rw [hwx] at h1
    have h2 := hmesh σ hσ v hvhull x hxσ
    have h3 := hclose x hxR
    have h4 : dist (ec (D v)) (simplicialMap R φ x) ≤
        dist (ec (D v)) (ec (D x)) + dist (simplicialMap R φ x) (ec (D x)) := by
      calc dist (ec (D v)) (simplicialMap R φ x)
          ≤ dist (ec (D v)) (ec (D x)) + dist (ec (D x)) (simplicialMap R φ x) :=
            dist_triangle _ _ _
        _ = dist (ec (D v)) (ec (D x)) + dist (simplicialMap R φ x) (ec (D x)) := by
            rw [dist_comm (ec (D x))]
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    apply hK
    refine ⟨simplicialMap R φ x, ?_, ?_⟩
    · exact mem_cthickening_of_dist_le _ (ec (D x)) ρ _ (mem_image_of_mem ec
        (mem_image_of_mem D hx)) ((hclose x hx).le.trans hτρ)
    · rw [regionGluedMap_of_mem D ec R φ hx]

end MetricAmbient



section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_pos_starInj_regionGluedMap (D : FiniteSurfaceMap M) {V : Set M}
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hVs : V ⊆ ec.source)
    (Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Nb : Set (EuclideanSpace ℝ (Fin 2))} (hsub : IsSubdivision R Rc) (hRfin : R.faces.Finite)
    (hlinear : ∀ s ∈ R.faces, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      EqOn (fun x => ec (D x)) A (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2)))))
    (hAR : Ac.faces ⊆ Rc.faces) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hinjR : ∀ v ∈ R.vertices, InjOn (⇑D) (closedStar R v))
    (hΩ : IsOpen Ω) (hΩR : D.domain ∩ Ω ⊆ Rc.space) (hNb : IsOpen Nb)
    (hNbfr : Rc.space \ Ω ⊆ Nb) (hNbA : Rc.space ∩ Nb ⊆ Ac.space)
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (hTfin : T.faces.Finite)
    (hTspace : T.space = D.domain) (hTstar : StarInj T (⇑D)) {ε : ℝ} (hε : 0 < ε)
    (hconvV : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < ε → z ∈ ⇑ec '' V) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ → StarInj T (regionGluedMap D ec R φ Rc) := by
  have : Finite R.faces := hRfin.to_subtype
  have : Finite T.faces := hTfin.to_subtype
  have hRsp : R.space = Rc.space := hsub.space_eq
  have hsrc : ∀ x ∈ Rc.space, D x ∈ ec.source := fun x hx => hVs (hRV hx)
  have hlin' : ∀ x ∈ Rc.space, simplicialMap R (fun v => ec (D v)) x = ec (D x) := fun x hx =>
    simplicialMap_eq_of_affine_faces R hlinear (hRsp ▸ hx)
  have hinj₀ : ∀ v ∈ R.vertices,
      InjOn (simplicialMap R (fun v => ec (D v))) (closedStar R v) := by
    intro v hv x hx y hy hxy
    have hxR : x ∈ Rc.space := hRsp ▸ closedStar_subset_space R v hx
    have hyR : y ∈ Rc.space := hRsp ▸ closedStar_subset_space R v hy
    rw [hlin' x hxR, hlin' y hyR] at hxy
    exact hinjR v hv hx hy (ec.injOn (hsrc x hxR) (hsrc y hyR) hxy)
  obtain ⟨δR, hδR, hδRinj⟩ :=
    exists_injOn_closedStar_of_small_vertex_perturbation R (fun v => ec (D v)) hinj₀
  set τ₀ : ℝ := min δR ε
  have hτ₀pos : 0 < τ₀ := lt_min hδR hε
  have hRcc : IsClosed Rc.space := hRsp ▸ (isPolyhedron_space R).isCompact.isClosed
  have hKc : closure (Rc.space \ Ac.space) ⊆ Ω :=
    closure_sdiff_subset_of_frontier_cover hRcc hNb hNbfr hNbA
  have hclose : ∀ {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
      {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {τ : ℝ},
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ →
        ∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ec (D x)) < τ := by
    intro Bv φ τ hadm x hx
    rw [← hlin' x hx]
    exact dist_simplicialMap_lt_of_dist_vertices_lt R hadm.2.2.1 (hRsp ▸ hx)
  have hfixA : ∀ {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
      {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {τ : ℝ},
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ →
        ∀ x ∈ Ac.space, simplicialMap R φ x = ec (D x) := by
    intro Bv φ τ hadm x hx
    have hxR : x ∈ Rc.space := by
      obtain ⟨t, ht, hxt⟩ := Ac.mem_space_iff.mp hx
      exact Rc.convexHull_subset_space (hAR ht) hxt
    rw [hsub.simplicialMap_eqOn_of_eqOn_vertices hAR (ψ := fun v => ec (D v))
      (fun v hv hvA => hadm.2.2.2.1 v hv hvA) hx]
    exact hlin' x hxR
  let P : (EuclideanSpace ℝ (Fin 2) → M) → Prop := fun g =>
    ∃ (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ₀ ∧ g = regionGluedMap D ec R φ Rc
  have hmapsP : ∀ {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
      {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)},
      AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ₀ →
        MapsTo (simplicialMap R φ) Rc.space (⇑ec '' V) := fun hadm x hx =>
    hconvV x hx _ ((hclose hadm x hx).trans_le (min_le_right _ _))
  have hlocal : ∀ z ∈ T.space, ∃ G : Set (EuclideanSpace ℝ (Fin 2)), IsOpen G ∧ z ∈ G ∧
      ∀ g, P g → InjOn g (T.space ∩ G) := by
    intro z hz
    rw [hTspace] at hz
    by_cases hzΩ : z ∈ Ω
    · have hzR : z ∈ R.space := hRsp ▸ hΩR ⟨hz, hzΩ⟩
      obtain ⟨w, hw, G₁, hG₁o, hzG₁, hG₁sub⟩ := exists_isOpen_inter_space_subset_closedStar R hzR
      refine ⟨Ω ∩ G₁, hΩ.inter hG₁o, ⟨hzΩ, hzG₁⟩, ?_⟩
      rintro g ⟨Bv, φ, hadm, rfl⟩ x hx y hy hxy
      rw [hTspace] at hx hy
      have hxR : x ∈ Rc.space := hΩR ⟨hx.1, hx.2.1⟩
      have hyR : y ∈ Rc.space := hΩR ⟨hy.1, hy.2.1⟩
      have hxS : x ∈ closedStar R w := hG₁sub ⟨hx.2.2, hRsp ▸ hxR⟩
      have hyS : y ∈ closedStar R w := hG₁sub ⟨hy.2.2, hRsp ▸ hyR⟩
      have hpx := (regionGluedMap_chart_of_mem D ec hVs R Rc φ (hmapsP hadm) hxR).2
      have hpy := (regionGluedMap_chart_of_mem D ec hVs R Rc φ (hmapsP hadm) hyR).2
      have hpxy : simplicialMap R φ x = simplicialMap R φ y := by
        rw [← hpx, ← hpy, hxy]
      exact hδRinj φ (fun v hv => (hadm.2.2.1 v hv).trans_le (min_le_left _ _)) w hw hxS hyS hpxy
    · have hzK : z ∉ closure (Rc.space \ Ac.space) := fun h => hzΩ (hKc h)
      obtain ⟨U, hU, hUinj⟩ := hloc z hz
      obtain ⟨O, hOo, hzO, hOU⟩ := mem_nhdsWithin.mp hU
      refine ⟨(closure (Rc.space \ Ac.space))ᶜ ∩ O, isClosed_closure.isOpen_compl.inter hOo,
        ⟨hzK, hzO⟩, ?_⟩
      rintro g ⟨Bv, φ, hadm, rfl⟩
      rw [hTspace]
      have heq : EqOn (⇑D) (regionGluedMap D ec R φ Rc)
          (D.domain ∩ ((closure (Rc.space \ Ac.space))ᶜ ∩ O)) := by
        rintro x ⟨hxD, hxK, -⟩
        by_cases hxR : x ∈ Rc.space
        · have hxA : x ∈ Ac.space := by
            by_contra hxA
            exact hxK (subset_closure ⟨hxR, hxA⟩)
          rw [regionGluedMap_of_mem D ec R φ hxR, hfixA hadm x hxA, ec.left_inv (hsrc x hxR)]
        · rw [regionGluedMap_of_notMem D ec R Rc φ hxR]
      refine (hUinj.mono ?_).congr heq
      rintro x ⟨hxD, -, hxO⟩
      exact hOU ⟨hxO, hxD⟩
  have hDc : ContinuousOn (⇑D) T.space := hTspace ▸ D.continuousOn
  obtain ⟨m, hm, hmT⟩ := starInj_of_forall_injOn_nhds T hDc hTstar P hlocal
  have hRcomp : IsCompact Rc.space := hRsp ▸ (isPolyhedron_space R).isCompact
  have hK₁ : IsCompact (⇑ec '' (⇑D '' Rc.space)) :=
    (hRcomp.image_of_continuousOn (D.continuousOn.mono hRdom)).image_of_continuousOn
      (ec.continuousOn.mono fun _ ⟨x, hx, hxy⟩ => hxy ▸ hsrc x hx)
  have hK₁t : ⇑ec '' (⇑D '' Rc.space) ⊆ ec.target := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ec.map_source (hsrc x hx)
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ := OpenPartialHomeomorph.exists_pos_dist_symm_lt ec hK₁ hK₁t hm
  refine ⟨min τ₀ τ₁, lt_min hτ₀pos hτ₁, fun Bv φ hadm => ?_⟩
  have hadm₀ : AdmissibleVertexMap D ec ℓ Lc Ac R Bv φ τ₀ := hadm.mono (min_le_left _ _)
  refine hmT _ ⟨Bv, φ, hadm₀, rfl⟩ fun x hx => ?_
  rw [hTspace] at hx
  by_cases hxR : x ∈ Rc.space
  · have hk : ec (D x) ∈ ⇑ec '' (⇑D '' Rc.space) := mem_image_of_mem ec (mem_image_of_mem D hxR)
    have h1 := (hτ₁' _ hk _ ((hclose hadm x hxR).trans_le (min_le_right _ _))).2
    rw [regionGluedMap_of_mem D ec R φ hxR]
    rwa [ec.left_inv (hsrc x hxR)] at h1
  · rw [regionGluedMap_of_notMem D ec R Rc φ hxR, dist_self]
    exact hm

end MetricAmbient


end RauzyN4.AnnularNormalization

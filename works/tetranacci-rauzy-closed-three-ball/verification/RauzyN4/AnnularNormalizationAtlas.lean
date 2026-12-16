import RauzyN4.AnnularNormalizationWallBlocks
import RauzyN4.AnnularNormalizationGluing
import RauzyN4.AnnularCutOutPiece
import RauzyN4.AnnularNormalizationPreparation

/-!
The finite target atlas is selected over the actual compact double locus.
Every chart support lies in a prescribed open set, so a compact clean
marked region can be kept pointwise fixed throughout normalization.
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

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A finite adapted atlas over the actual compact set, with supports
contained in the prescribed open region. -/
theorem exists_finiteAdaptedCover_of_isCompact [T2Space M] (BdM C : Set M)
    {S O : Set M} (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O)
    (hchart : ∀ (y : M) (U : Set M), U ∈ 𝓝 y →
      ∃ (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
        (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
        ec ∈ (plGroupoid 3).maximalAtlas M ∧ ℓ ≠ 0 ∧ y ∈ ec.source ∧ ec.source ⊆ U ∧
          (∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x)) ∧
          (∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0)) :
    ∃ (n : ℕ) (W V : ℕ → Set M),
      (∀ j, IsOpen (W j)) ∧ (∀ j, IsOpen (V j)) ∧ (∀ j, closure (W j) ⊆ V j) ∧
        (∀ j, n ≤ j → W j = ∅) ∧ S ⊆ ⋃ j, W j ∧ (∀ j, V j ⊆ O) ∧
        ∀ j < n, ∃ (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
          (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
          ec ∈ (plGroupoid 3).maximalAtlas M ∧ ℓ ≠ 0 ∧ closure (V j) ⊆ ec.source ∧
            (∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x)) ∧
            (∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0) := by
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (H := EuclideanSpace ℝ (Fin 3)) M
  have key : ∀ y : S, ∃ (Wy Vy : Set M)
      (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
      (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
      IsOpen Wy ∧ (y : M) ∈ Wy ∧ IsOpen Vy ∧ closure Wy ⊆ Vy ∧
        closure Vy ⊆ ec.source ∧ Vy ⊆ O ∧
        ec ∈ (plGroupoid 3).maximalAtlas M ∧ ℓ ≠ 0 ∧
        (∀ x ∈ ec.source, x ∈ C ↔ 0 ≤ ℓ (ec x)) ∧
        (∀ x ∈ ec.source, x ∈ BdM ↔ ℓ (ec x) = 0) := by
    intro y
    obtain ⟨ec, ℓ, hec, hℓ, hy, hecO, hC, hBd⟩ :=
      hchart y O (hO.mem_nhds (hSO y.property))
    obtain ⟨s, hs, hsub, hcomp⟩ := local_compact_nhds (ec.open_source.mem_nhds hy)
    have hVopen : IsOpen (interior s) := isOpen_interior
    have hyV : (y : M) ∈ interior s := mem_interior_iff_mem_nhds.2 hs
    have hclV : closure (interior s) ⊆ ec.source :=
      (closure_mono interior_subset).trans (hcomp.isClosed.closure_eq.subset.trans hsub)
    obtain ⟨s', hs', hsub', hcomp'⟩ := local_compact_nhds (hVopen.mem_nhds hyV)
    exact ⟨interior s', interior s, ec, ℓ, isOpen_interior,
      mem_interior_iff_mem_nhds.2 hs', hVopen,
      (closure_mono interior_subset).trans (hcomp'.isClosed.closure_eq.subset.trans hsub'),
      hclV, (subset_closure.trans hclV).trans hecO, hec, hℓ, hC, hBd⟩
  choose Wy Vy ecy ℓy hWopen hymem hVyopen hWVy hVycl hVyO hecm hℓne hCm hBdm using key
  obtain ⟨t, hcover⟩ := hS.elim_finite_subcover Wy hWopen
    (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hymem ⟨y, hy⟩⟩)
  let p : ∀ j : ℕ, j < t.card → S :=
    fun j h => ((t.equivFin.symm ⟨j, h⟩ : {x // x ∈ t}) : S)
  refine ⟨t.card, fun j => if h : j < t.card then Wy (p j h) else ∅,
    fun j => if h : j < t.card then Vy (p j h) else ∅, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j < t.card
    · simp only [dif_pos h]
      exact hWopen _
    · simp only [dif_neg h]
      exact isOpen_empty
  · intro j
    by_cases h : j < t.card
    · simp only [dif_pos h]
      exact hVyopen _
    · simp only [dif_neg h]
      exact isOpen_empty
  · intro j
    by_cases h : j < t.card
    · simp only [dif_pos h]
      exact hWVy _
    · simp only [dif_neg h, closure_empty]
      exact Subset.rfl
  · intro j hj
    exact dif_neg (not_lt.2 hj)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
    refine mem_iUnion.mpr ⟨((t.equivFin ⟨y, hy⟩ : Fin t.card) : ℕ), ?_⟩
    rw [dif_pos (t.equivFin ⟨y, hy⟩).isLt]
    have hval : p ((t.equivFin ⟨y, hy⟩ : Fin t.card) : ℕ) (t.equivFin ⟨y, hy⟩).isLt = y :=
      congrArg Subtype.val (t.equivFin.symm_apply_apply ⟨y, hy⟩)
    rw [hval]
    exact hxy
  · intro j
    by_cases h : j < t.card
    · simp only [dif_pos h]
      exact hVyO _
    · simp only [dif_neg h]
      exact empty_subset _
  · intro j hj
    refine ⟨ecy (p j hj), ℓy (p j hj), hecm _, hℓne _, ?_, hCm _, hBdm _⟩
    simp only [dif_pos hj]
    exact hVycl _

end Ambient

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem exists_normalCrossing_of_hasWallProductBlocks [T2Space M] (D : FiniteSurfaceMap M)
    {BdM C Z : Set M} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb : ι → Set M}
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {η : ℝ}
    (hec : ∀ i, ec i ∈ (plGroupoid 3).maximalAtlas M) (hℓ : ∀ i, ℓ i ≠ 0)
    (hBdchart : ∀ i, ∀ x ∈ (ec i).source, x ∈ BdM ↔ ℓ i (ec i x) = 0)
    (h : HasWallProductBlocks (⇑D) D.domain ec ℓ Eb BdM C Q ρ Z η) :
    ∃ O : Set M, IsOpen O ∧ Z ⊆ O ∧
      ∀ y ∈ doublePointSet (⇑D) D.domain ∩ O,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ ⇑D ⁻¹' e.source)
            (⇑e '' (e.source ∩ BdM)) (e y) := by
  obtain ⟨-, N, m, j, A, r, tlo, SA, SB, a, b, La, Lb, hN, hZN, hcov, -, hblk⟩ := h
  refine ⟨N, hN, hZN, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hy)
  exact hasPLNormalDoubleCrossingAt_of_isStableCrossingBlock D (ec (j i)) (ℓ (j i))
    (hec (j i)) (hℓ (j i)) (hBdchart (j i)) (hblk i).1 hy.1 hi

end Ambient

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem eq_regionGluedMap_of_eqOn {D D' : FiniteSurfaceMap M}
    {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {Rs Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hglue : EqOn (⇑D') (fun x => ec.symm (simplicialMap Rs φ x)) Rc.space)
    (hglueoff : EqOn (⇑D') (⇑D) Rc.spaceᶜ) :
    ⇑D' = regionGluedMap D ec Rs φ Rc := by
  classical
  funext x
  by_cases hx : x ∈ Rc.space
  · simp only [regionGluedMap, if_pos hx]
    exact hglue hx
  · simp only [regionGluedMap, if_neg hx]
    exact hglueoff hx

open Classical in
theorem freeSourceGerm_of_mem_closure (D : FiniteSurfaceMap M) {W V : Set M} {ε : ℝ}
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (Rc Ac Rs : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {Ω Nb : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hsub : IsSubdivision Rs Rc) (hVec : V ⊆ ec.source) (hΩ : IsOpen Ω)
    (hΩcover : D.domain ∩ ⇑D ⁻¹' closure W ⊆ Ω) (hΩR : D.domain ∩ Ω ⊆ Rc.space)
    (hNbfr : Rc.space \ Ω ⊆ Nb) (hNbA : Rc.space ∩ Nb ⊆ Ac.space)
    (hsmall : ∀ x ∈ Rc.space, dist (simplicialMap Rs φ x) (ec (D x)) < ε)
    (hactive : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < ε → ec.symm z ∈ closure W → x ∈ Rc.space \ Ac.space)
    (hsep : ∀ σ ∈ Rs.faces, (∃ v ∈ σ, v ∈ Ac.space) →
      Disjoint (simplicialMap Rs φ '' convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))))
        (⇑ec '' closure W))
    (hmaps : MapsTo (simplicialMap Rs φ) Rc.space (⇑ec '' V))
    {y : M} (hy : y ∈ closure W) :
    FreeSourceGerm Rs Ac (regionGluedMap D ec Rs φ Rc) D.domain y := by
  classical
  intro x hx
  have hxdom : x ∈ D.domain := hx.1
  have hxy : regionGluedMap D ec Rs φ Rc x = y := hx.2
  have hxR : x ∈ Rc.space := by
    by_contra hxR
    have hDx : D x = y := by
      rw [← hxy]
      simp only [regionGluedMap, if_neg hxR]
    exact hxR (hΩR ⟨hxdom, hΩcover ⟨hxdom, by simp only [mem_preimage, hDx]; exact hy⟩⟩)
  have hgx : ec.symm (simplicialMap Rs φ x) = y := by
    rw [← hxy]
    simp only [regionGluedMap, if_pos hxR]
  have hxA : x ∈ Rc.space \ Ac.space :=
    hactive x hxR _ (hsmall x hxR) (by rw [hgx]; exact hy)
  have hxΩ : x ∈ Ω := by
    by_contra hxo
    exact hxA.2 (hNbA ⟨hxR, hNbfr ⟨hxR, hxo⟩⟩)
  refine ⟨?_, ?_⟩
  · rw [hsub.space_eq]
    exact mem_nhdsWithin.2 ⟨Ω, hΩ, hxΩ, fun z hz => hΩR ⟨hz.2, hz.1⟩⟩
  · intro σ hσ hxσ v hv hvA
    obtain ⟨w, hwV, hw⟩ := hmaps hxR
    have hecy : ec y = simplicialMap Rs φ x := by
      rw [← hgx, ← hw, ec.left_inv (hVec hwV)]
    exact Set.disjoint_left.mp (hsep σ hσ ⟨v, hv, hvA⟩) ⟨x, hxσ, rfl⟩ ⟨y, hy, hecy⟩

end MetricAmbient



section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_normalizationPreparation_on_prescribedRegion [CompactSpace M]
    (D : FiniteSurfaceMap M) {BdM B W V : Set M}
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (hfiber : ∀ y, (D.domain ∩ ⇑D ⁻¹' {y}).encard ≤ 2)
    (hbuffer : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    (hVopen : IsOpen V) (hWV : closure W ⊆ V)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hVec : V ⊆ ec.source)
    (Rc Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hRfin : Rc.faces.Finite) (hAR : Ac.faces ⊆ Rc.faces)
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hAfree : Disjoint Ac.space (⇑D ⁻¹' closure W)) :
    ∃ (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) (κ δ ε : ℝ),
      0 < κ ∧ 0 < δ ∧ 0 < ε ∧ T.faces.Finite ∧ T.space = D.domain ∧ StarInj T (⇑D) ∧
        (∀ g : EuclideanSpace ℝ (Fin 2) → M, (∀ x ∈ D.domain, dist (g x) (D x) < δ) →
          StarInj T g → UniformInjectivityScale D.domain g κ ∧
            ∀ y, (D.domain ∩ g ⁻¹' {y}).encard ≤ 2) ∧
        (∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (D x)) < ε → z ∈ ⇑ec '' V ∧ dist (ec.symm z) (D x) < δ) ∧
        (∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (D x)) < ε → ec.symm z ∈ closure W → x ∈ Rc.space \ Ac.space) ∧
        ∀ x ∈ Rc.space ∩ frontier D.domain, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (D x)) < ε → ec.symm z ∈ BdM → B ∈ 𝓝[BdM] (ec.symm z) := by
  let _ := ‹CompactSpace M›
  let _ := hWV
  obtain ⟨T₀, hT₀fin, hT₀sp⟩ := D.domainData.isPolyhedron.exists_simplicialComplex
  have : Finite T₀.faces := hT₀fin.to_subtype
  have hloc₀ : IsLocallyInjective (T₀.space.domRestrict ⇑D) := by
    rw [hT₀sp]
    exact Covering.isLocallyInjective_domRestrict_iff.mpr hloc
  obtain ⟨T, hT, hTfin, hTstar⟩ := exists_isSubdivision_injOn_starComplex T₀ (⇑D) hloc₀
  have : Finite T.faces := hTfin.to_subtype
  have hTsp : T.space = D.domain := hT.space_eq.trans hT₀sp
  obtain ⟨κ, δ, hκ, hδ, hcert⟩ := exists_uniformInjectivityScale_and_fiber_encard_le_two_of_close
    T (⇑D) (by rw [hTsp]; exact D.continuousOn) (by rw [hTsp]; exact hfiber)
  have : Finite Rc.faces := hRfin.to_subtype
  have : Finite Ac.faces := (hRfin.subset hAR).to_subtype
  have hRc : IsCompact Rc.space := (isPolyhedron_space Rc).isCompact
  have hAc : IsCompact Ac.space := (isPolyhedron_space Ac).isCompact
  have hAR' : Ac.space ⊆ Rc.space := space_mono_of_faces_subset hAR
  have hDR : ContinuousOn (⇑D) Rc.space := D.continuousOn.mono hRdom
  have hKA : IsCompact (⇑D '' Ac.space) := hAc.image_of_continuousOn (hDR.mono hAR')
  obtain ⟨d₀, hd₀, hd₀sub⟩ := hKA.exists_thickening_subset_open isClosed_closure.isOpen_compl
    (by
      rintro _ ⟨x, hx, rfl⟩ hxW
      exact Set.disjoint_left.mp hAfree hx hxW)
  let G : Set M := ⋃ O ∈ {O : Set M | IsOpen O ∧ O ∩ BdM ⊆ B}, O
  have hG : IsOpen G := isOpen_biUnion fun O hO => hO.1
  have hGB : ∀ m ∈ G, B ∈ 𝓝[BdM] m := by
    intro m hm
    obtain ⟨O, hO, hmO⟩ := mem_iUnion₂.mp hm
    exact mem_nhdsWithin.mpr ⟨O, hO.1, hmO, hO.2⟩
  have hKF : IsCompact (⇑D '' (Rc.space ∩ frontier D.domain)) :=
    (hRc.inter_right isClosed_frontier).image_of_continuousOn (hDR.mono inter_subset_left)
  obtain ⟨d₁, hd₁, hd₁sub⟩ := hKF.exists_thickening_subset_open hG
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨O, hO, hxO, hOB⟩ := mem_nhdsWithin.mp
        (hbuffer (D x) ⟨⟨x, hx.2⟩, D.boundary_apply ⟨x, hx.2⟩⟩)
      exact mem_iUnion₂.mpr ⟨O, ⟨hO, hOB⟩, hxO⟩)
  have hKR : IsCompact (⇑D '' Rc.space) := hRc.image_of_continuousOn hDR
  have hKRV : ⇑D '' Rc.space ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hRV hx
  have hKe : IsCompact (⇑ec '' (⇑D '' Rc.space)) :=
    hKR.image_of_continuousOn (ec.continuousOn.mono (hKRV.trans hVec))
  have hVe : IsOpen (⇑ec '' V) := ec.isOpen_image_of_subset_source hVopen hVec
  obtain ⟨ε₁, hε₁, hε₁sub⟩ := hKe.exists_cthickening_subset_open hVe (image_mono hKRV)
  have hLc : IsCompact (cthickening ε₁ (⇑ec '' (⇑D '' Rc.space))) := hKe.cthickening
  have hLt : cthickening ε₁ (⇑ec '' (⇑D '' Rc.space)) ⊆ ec.target := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := hε₁sub hz
    exact ec.map_source (hVec hm)
  have huc := Metric.uniformContinuousOn_iff.mp
    (hLc.uniformContinuousOn_of_continuous (ec.continuousOn_symm.mono hLt))
  obtain ⟨ε₂, hε₂, hε₂uc⟩ := huc (min δ (min d₀ d₁)) (lt_min hδ (lt_min hd₀ hd₁))
  have hclose : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < min ε₁ ε₂ →
        z ∈ ⇑ec '' V ∧ dist (ec.symm z) (D x) < min δ (min d₀ d₁) := by
    intro x hx z hz
    have hmem : ec (D x) ∈ ⇑ec '' (⇑D '' Rc.space) := ⟨D x, ⟨x, hx, rfl⟩, rfl⟩
    have hzL : z ∈ cthickening ε₁ (⇑ec '' (⇑D '' Rc.space)) :=
      mem_cthickening_of_dist_le z (ec (D x)) ε₁ _ hmem (hz.trans_le (min_le_left _ _)).le
    have hdist := hε₂uc z hzL (ec (D x)) (self_subset_cthickening _ hmem)
      (hz.trans_le (min_le_right _ _))
    rw [ec.left_inv (hVec (hRV hx))] at hdist
    exact ⟨hε₁sub hzL, hdist⟩
  refine ⟨T, κ, δ, min ε₁ ε₂, hκ, hδ, lt_min hε₁ hε₂, hTfin, hTsp, hTstar, ?_, ?_, ?_, ?_⟩
  · intro g hg hstar
    rw [← hTsp] at hg ⊢
    exact hcert g hg hstar
  · intro x hx z hz
    obtain ⟨hzV, hdist⟩ := hclose x hx z hz
    exact ⟨hzV, hdist.trans_le (min_le_left _ _)⟩
  · intro x hx z hz hzW
    refine ⟨hx, fun hxA => ?_⟩
    have hdist := (hclose x hx z hz).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact hd₀sub (mem_thickening_iff.mpr ⟨D x, ⟨x, hxA, rfl⟩, hdist⟩) hzW
  · intro x hx z hz _
    have hdist := (hclose x hx.1 z hz).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact hGB _ (hd₁sub (mem_thickening_iff.mpr ⟨D x, ⟨x, hx, rfl⟩, hdist⟩))


end MetricAmbient


section CutOut

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem FiniteSurfaceMap.exists_cutOutPiece_of_closure_subset
    (D : FiniteSurfaceMap M)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hDK : D.domain = K.space)
    {V₀ V : Set M} (hV : IsOpen V) (hV₀ : closure V₀ ⊆ V) :
    ∃ (Rc Lc Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
      (Ω Nb : Set (EuclideanSpace ℝ (Fin 2))),
      Rc.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 2 Rc ∧
        Lc.faces ⊆ Rc.faces ∧ Ac.faces ⊆ Rc.faces ∧
        Rc.space ⊆ D.domain ∧ Rc.space ⊆ (⇑D) ⁻¹' V ∧
        Lc.space = Rc.space ∩ frontier D.domain ∧
        IsOpen Ω ∧ D.domain ∩ (⇑D) ⁻¹' closure V₀ ⊆ Ω ∧ D.domain ∩ Ω ⊆ Rc.space ∧
        IsOpen Nb ∧ Rc.space \ Ω ⊆ Nb ∧ Rc.space ∩ Nb ⊆ Ac.space ∧
        Disjoint Ac.space ((⇑D) ⁻¹' closure V₀) := by
  have hfront : frontier K.space = (boundaryComplex 2 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
  obtain ⟨Rc, Lc, Ac, Ω, Nb, hRfin, hRman, hLR, hAR, hRdom, hRV, hLspace,
    hΩ, hΩcover, hΩR, hNb, hNbfr, hNbA, hAfree⟩ :=
    AnnularCutOutPiece.exists_cut_out_piece K hK (⇑D)
      (by rw [← hDK]; exact D.continuousOn) hV hV₀
  rw [← hDK] at hRdom hΩcover hΩR
  simp only [boundaryComplex_eq_canonical] at hfront hLspace
  rw [← hfront, ← hDK] at hLspace
  exact ⟨Rc, Lc, Ac, Ω, Nb, hRfin, hRman, hLR, hAR, hRdom, hRV, hLspace,
    hΩ, hΩcover, hΩR, hNb, hNbfr, hNbA, hAfree⟩

end CutOut

section PrescribedStars

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem exists_normalizationPreparation_on_prescribedStars [CompactSpace M]
    (D : FiniteSurfaceMap M)
    (T : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hTfin : T.faces.Finite) (hTsp : T.space = D.domain) (hTstar : StarInj T (⇑D))
    {BdM B W V : Set M}
    (hloc : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U)
    (hfiber : ∀ y, (D.domain ∩ ⇑D ⁻¹' {y}).encard ≤ 2)
    (hbuffer : ∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z)
    (hVopen : IsOpen V) (hWV : closure W ⊆ V)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hVec : V ⊆ ec.source)
    (Rc Ac : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (hRfin : Rc.faces.Finite) (hAR : Ac.faces ⊆ Rc.faces)
    (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hAfree : Disjoint Ac.space (⇑D ⁻¹' closure W)) :
    ∃ (κ δ ε : ℝ),
      0 < κ ∧ 0 < δ ∧ 0 < ε ∧
        (∀ g : EuclideanSpace ℝ (Fin 2) → M, (∀ x ∈ D.domain, dist (g x) (D x) < δ) →
          StarInj T g → UniformInjectivityScale D.domain g κ ∧
            ∀ y, (D.domain ∩ g ⁻¹' {y}).encard ≤ 2) ∧
        (∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (D x)) < ε → z ∈ ⇑ec '' V ∧ dist (ec.symm z) (D x) < δ) ∧
        (∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (D x)) < ε → ec.symm z ∈ closure W → x ∈ Rc.space \ Ac.space) ∧
        ∀ x ∈ Rc.space ∩ frontier D.domain, ∀ z : EuclideanSpace ℝ (Fin 3),
          dist z (ec (D x)) < ε → ec.symm z ∈ BdM → B ∈ 𝓝[BdM] (ec.symm z) := by
  let _ := ‹CompactSpace M›
  let _ := hWV
  let _ := hloc
  letI : Finite T.faces := hTfin.to_subtype
  obtain ⟨κ, δ, hκ, hδ, hcert⟩ := exists_uniformInjectivityScale_and_fiber_encard_le_two_of_close
    T (⇑D) (by rw [hTsp]; exact D.continuousOn) (by rw [hTsp]; exact hfiber)
  have : Finite Rc.faces := hRfin.to_subtype
  have : Finite Ac.faces := (hRfin.subset hAR).to_subtype
  have hRc : IsCompact Rc.space := (isPolyhedron_space Rc).isCompact
  have hAc : IsCompact Ac.space := (isPolyhedron_space Ac).isCompact
  have hAR' : Ac.space ⊆ Rc.space := space_mono_of_faces_subset hAR
  have hDR : ContinuousOn (⇑D) Rc.space := D.continuousOn.mono hRdom
  have hKA : IsCompact (⇑D '' Ac.space) := hAc.image_of_continuousOn (hDR.mono hAR')
  obtain ⟨d₀, hd₀, hd₀sub⟩ := hKA.exists_thickening_subset_open isClosed_closure.isOpen_compl
    (by
      rintro _ ⟨x, hx, rfl⟩ hxW
      exact Set.disjoint_left.mp hAfree hx hxW)
  let G : Set M := ⋃ O ∈ {O : Set M | IsOpen O ∧ O ∩ BdM ⊆ B}, O
  have hG : IsOpen G := isOpen_biUnion fun O hO => hO.1
  have hGB : ∀ m ∈ G, B ∈ 𝓝[BdM] m := by
    intro m hm
    obtain ⟨O, hO, hmO⟩ := mem_iUnion₂.mp hm
    exact mem_nhdsWithin.mpr ⟨O, hO.1, hmO, hO.2⟩
  have hKF : IsCompact (⇑D '' (Rc.space ∩ frontier D.domain)) :=
    (hRc.inter_right isClosed_frontier).image_of_continuousOn (hDR.mono inter_subset_left)
  obtain ⟨d₁, hd₁, hd₁sub⟩ := hKF.exists_thickening_subset_open hG
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨O, hO, hxO, hOB⟩ := mem_nhdsWithin.mp
        (hbuffer (D x) ⟨⟨x, hx.2⟩, D.boundary_apply ⟨x, hx.2⟩⟩)
      exact mem_iUnion₂.mpr ⟨O, ⟨hO, hOB⟩, hxO⟩)
  have hKR : IsCompact (⇑D '' Rc.space) := hRc.image_of_continuousOn hDR
  have hKRV : ⇑D '' Rc.space ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hRV hx
  have hKe : IsCompact (⇑ec '' (⇑D '' Rc.space)) :=
    hKR.image_of_continuousOn (ec.continuousOn.mono (hKRV.trans hVec))
  have hVe : IsOpen (⇑ec '' V) := ec.isOpen_image_of_subset_source hVopen hVec
  obtain ⟨ε₁, hε₁, hε₁sub⟩ := hKe.exists_cthickening_subset_open hVe (image_mono hKRV)
  have hLc : IsCompact (cthickening ε₁ (⇑ec '' (⇑D '' Rc.space))) := hKe.cthickening
  have hLt : cthickening ε₁ (⇑ec '' (⇑D '' Rc.space)) ⊆ ec.target := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := hε₁sub hz
    exact ec.map_source (hVec hm)
  have huc := Metric.uniformContinuousOn_iff.mp
    (hLc.uniformContinuousOn_of_continuous (ec.continuousOn_symm.mono hLt))
  obtain ⟨ε₂, hε₂, hε₂uc⟩ := huc (min δ (min d₀ d₁)) (lt_min hδ (lt_min hd₀ hd₁))
  have hclose : ∀ x ∈ Rc.space, ∀ z : EuclideanSpace ℝ (Fin 3),
      dist z (ec (D x)) < min ε₁ ε₂ →
        z ∈ ⇑ec '' V ∧ dist (ec.symm z) (D x) < min δ (min d₀ d₁) := by
    intro x hx z hz
    have hmem : ec (D x) ∈ ⇑ec '' (⇑D '' Rc.space) := ⟨D x, ⟨x, hx, rfl⟩, rfl⟩
    have hzL : z ∈ cthickening ε₁ (⇑ec '' (⇑D '' Rc.space)) :=
      mem_cthickening_of_dist_le z (ec (D x)) ε₁ _ hmem (hz.trans_le (min_le_left _ _)).le
    have hdist := hε₂uc z hzL (ec (D x)) (self_subset_cthickening _ hmem)
      (hz.trans_le (min_le_right _ _))
    rw [ec.left_inv (hVec (hRV hx))] at hdist
    exact ⟨hε₁sub hzL, hdist⟩
  refine ⟨κ, δ, min ε₁ ε₂, hκ, hδ, lt_min hε₁ hε₂, ?_, ?_, ?_, ?_⟩
  · intro g hg hstar
    rw [← hTsp] at hg ⊢
    exact hcert g hg hstar
  · intro x hx z hz
    obtain ⟨hzV, hdist⟩ := hclose x hx z hz
    exact ⟨hzV, hdist.trans_le (min_le_left _ _)⟩
  · intro x hx z hz hzW
    refine ⟨hx, fun hxA => ?_⟩
    have hdist := (hclose x hx z hz).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact hd₀sub (mem_thickening_iff.mpr ⟨D x, ⟨x, hxA, rfl⟩, hdist⟩) hzW
  · intro x hx z hz _
    have hdist := (hclose x hx.1 z hz).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact hGB _ (hd₁sub (mem_thickening_iff.mpr ⟨D x, ⟨x, hx, rfl⟩, hdist⟩))


end PrescribedStars


end RauzyN4.AnnularNormalization

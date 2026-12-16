import RauzyN4.FiniteSurfaceMap
import RauzyN4.AnnularPlaneTransport
import RauzyN4.PlanarAnnulusSource
import RauzyN4.AnnularNormalCircleOrientation

/-!
The actual E2 consumer of the annular orientation obstruction.
The whole source is the given finite surface map with its actual standard
annulus parameter.  Its product-plane triangulation, intrinsic boundary
and orientation are constructed internally.  Raw fibers and normal
crossings are transported through a fixed linear PL equivalence.
The resulting two source circles are then produced on the original E2
carrier, with degree-one PL maps to the actual selected target branch.
-/
noncomputable section
open Set Topology Classical Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularEuclideanCircleSplit
open AnnularNormalization AnnularPlaneTransport
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local instance : DecidableEq (ℝ × ℝ) := Classical.decEq _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- No source-orientation or source-triangulation oracle is needed:
both are produced from the actual annulus parameter and planar geometry. -/
theorem not_connected_actual_euclidean_preimage
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) (horL : IsOrientable 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (κ : (Fin 3 → ℝ) × ℝ → Plane),
      IsPLHomeomorphOn κ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) D.domain →
      (∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U) →
      (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
      ∀ {BdM : Set L.space},
        D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain →
        (∀ y ∈ doublePointSet (⇑D) D.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
              (⇑e '' (e.source ∩ BdM)) (e y)) →
        ∀ {Γ : Set E}, IsPLSphere 1 Γ →
          Γ ⊆ doublePointSet (Subtype.val ∘ ⇑D) D.domain →
          Disjoint Γ (Subtype.val '' BdM) →
          IsClosed (doublePointSet (Subtype.val ∘ ⇑D) D.domain \ Γ) →
          ¬ ConnectedSpace ↥(D.domain ∩ (Subtype.val ∘ ⇑D) ⁻¹' Γ) := by
  let _ := combinatorialChartedSpace L hL
  intro D κ hκ hloc hfiber BdM hproper hnormal Γ hΓ hΓD hΓBd hrest hconn
  let e : Plane ≃L[ℝ] ℝ × ℝ := euclideanToPlane
  let P : Set (ℝ × ℝ) := e '' D.domain
  let F : Plane → E := Subtype.val ∘ ⇑D
  let f : (ℝ × ℝ) → L.space := ⇑D ∘ e.symm
  let B : Set E := Subtype.val '' BdM
  have he : IsPLHomeomorphOn e D.domain P := linear_image_pl e D.domainData.isPolyhedron
  have hP : IsPolyhedron P := D.domainData.isPolyhedron.image_of_isPiecewiseAffineOn
    he.isPiecewiseAffineOn e.injective.injOn
  obtain ⟨K, hKfin, hKspace⟩ := hP.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hinvImage : e.symm '' P = D.domain := by
    apply Subset.antisymm
    · rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [e.symm_apply_apply] using hz
    · intro x hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have heInv : IsPLHomeomorphOn e.symm K.space D.domain := by
    rw [hKspace, ← hinvImage]
    exact linear_image_pl e.symm hP
  have hκK : IsPLHomeomorphOn (e ∘ κ)
      (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) K.space := by
    rw [hKspace]
    exact hκ.trans he
  obtain ⟨hK, _⟩ := PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hκK
  obtain ⟨Z, _, hZcard, hKZ⟩ := exists_affineIndependent_openSimplex_superset
    2 (by simp [Module.finrank_prod]) (isPolyhedron_space K).isCompact.isBounded
  have horK : IsOrientable 2 K := isOrientable_of_space_subset_convexHull K hK Z hZcard
    (hKZ.trans (openSimplex_subset_convexHull Z))
  have hFpl : IsPiecewiseAffineOn F D.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn L hL D.domain D.toFun D.isPLOn
  have hf : ContinuousOn f K.space :=
    D.continuousOn.comp e.symm.continuous.continuousOn heInv.bijOn.mapsTo
  have hFnew : IsPiecewiseAffineOn (Subtype.val ∘ f) K.space := by
    have hs : K.space ∩ e.symm ⁻¹' D.domain = K.space := by
      apply Subset.antisymm inter_subset_left
      exact fun x hx => ⟨hx, heInv.bijOn.mapsTo hx⟩
    have h := hFpl.comp heInv.isPiecewiseAffineOn
    rw [hs] at h
    exact h.congr (fun x hx => rfl)
  have hlocF : ∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn F U := by
    intro x hx
    obtain ⟨U, hU, hinj⟩ := hloc x hx
    exact ⟨U, hU, fun a ha b hb hab => hinj ha hb (Subtype.ext hab)⟩
  have hlocNew : IsLocallyInjective (K.space.domRestrict (Subtype.val ∘ f)) := by
    rw [hKspace]
    exact isLocallyInjective_transport e.toHomeomorph D.domain F hlocF
  have hcardF : ∀ y, (D.domain ∩ F ⁻¹' {y}).encard ≤ 2 :=
    fiber_card_postcomp_injective D.domain (⇑D) Subtype.val Subtype.val_injective hfiber
  have hpreimage (T : Set E) : K.space ∩ (Subtype.val ∘ f) ⁻¹' T =
      e '' (D.domain ∩ F ⁻¹' T) := by
    rw [hKspace]
    exact inter_preimage_transport e.toEquiv D.domain F T
  have hdps : doublePointSet (Subtype.val ∘ f) K.space = doublePointSet F D.domain := by
    rw [hKspace]
    exact doublePointSet_transport e.toEquiv D.domain F
  have hcardNew : ∀ y, (K.space ∩ (Subtype.val ∘ f) ⁻¹' {y}).encard ≤ 2 := by
    intro y
    rw [hpreimage]
    exact (e.injective.injOn.encard_image).trans_le (hcardF y)
  have hproperF : D.domain ∩ F ⁻¹' B = frontier D.domain := by
    have hv : D.domain ∩ F ⁻¹' B = D.domain ∩ (⇑D) ⁻¹' BdM := by
      ext x
      refine and_congr_right fun _ => ?_
      exact Subtype.val_injective.mem_set_image
    exact hv.trans hproper
  have hfront : frontier K.space = e '' frontier D.domain := by
    rw [hKspace]
    exact (e.toHomeomorph.image_frontier D.domain).symm
  have hproperNew : K.space ∩ (Subtype.val ∘ f) ⁻¹' B = (boundaryComplex 2 K).space := by
    rw [hpreimage B, hproperF, ← hfront]
    exact frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [Module.finrank_prod]) K hK
  have hΓL : Γ ⊆ L.space := by
    intro y hy
    obtain ⟨x, _, _, _, _, hxy, _⟩ := hΓD hy
    exact hxy ▸ (D x).property
  have hΓDnew : Γ ⊆ doublePointSet (Subtype.val ∘ f) K.space := by
    rw [hdps]
    exact hΓD
  have hrestNew : IsClosed (doublePointSet (Subtype.val ∘ f) K.space \ Γ) := by
    rw [hdps]
    exact hrest
  have hDval : doublePointSet F D.domain =
      Subtype.val '' doublePointSet (⇑D) D.domain :=
    doublePointSet_comp_of_injOn (⇑D) Subtype.val D.domain Subtype.val_injective.injOn
  have hnormalNew : ∀ y : L.space, (y : E) ∈ Γ →
      ∃ ec ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ ec.source ∧
        HasPLDoubleCrossingAt (⇑ec ∘ f) (K.space ∩ f ⁻¹' ec.source) (ec y) := by
    intro y hyΓ
    have hyDval := hΓD hyΓ
    change (y : E) ∈ doublePointSet F D.domain at hyDval
    rw [hDval] at hyDval
    have hyD : y ∈ doublePointSet (⇑D) D.domain :=
      Subtype.val_injective.mem_set_image.mp hyDval
    have hyBd : y ∉ BdM := fun hy => Set.disjoint_left.mp hΓBd hyΓ ⟨y, hy, rfl⟩
    obtain ⟨ec, hec, hye, hc⟩ := hnormal y hyD
    have hyec : ec y ∉ (⇑ec) '' (ec.source ∩ BdM) := by
      rintro ⟨z, ⟨hzs, hzB⟩, hzy⟩
      exact hyBd (ec.injOn hzs hye hzy ▸ hzB)
    have hcross : HasPLDoubleCrossingAt (⇑ec ∘ ⇑D)
        (D.domain ∩ (⇑D) ⁻¹' ec.source) (ec y) := by
      rcases hc with ⟨hbad, _⟩ | ⟨_, hgood⟩
      · exact False.elim (hyec hbad)
      · exact hgood
    exact ⟨ec, hec, hye, doubleCrossing_precomp_in_chart heInv hcross⟩
  have hnot := AnnularNormalCircleOrientation.not_connected_actual_preimage L hL horL
    K hK horK f hf hFnew hlocNew hcardNew hΓ hΓL hΓDnew hΓBd hproperNew hrestNew hnormalNew
  have hconnected : IsConnected (D.domain ∩ F ⁻¹' Γ) := isConnected_iff_connectedSpace.mpr hconn
  have himageConnected : IsConnected (e '' (D.domain ∩ F ⁻¹' Γ)) :=
    hconnected.image e e.continuous.continuousOn
  rw [← hpreimage Γ] at himageConnected
  exact hnot (isConnected_iff_connectedSpace.mp himageConnected)

/-- The two actual source circles are constructed on the original E2
carrier.  Their full-preimage equality and degree-one PL branch maps are
retained, and pointwise properness places both circles in its interior. -/
theorem exists_two_actual_source_circles
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) (horL : IsOrientable 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ (D : FiniteSurfaceMap L.space) (κ : (Fin 3 → ℝ) × ℝ → Plane),
      IsPLHomeomorphOn κ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) D.domain →
      (∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U) →
      (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
      ∀ {BdM : Set L.space},
        D.domain ∩ (⇑D) ⁻¹' BdM = frontier D.domain →
        (∀ y ∈ doublePointSet (⇑D) D.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
              (⇑e '' (e.source ∩ BdM)) (e y)) →
        ∀ {Γ : Set E}, IsPLSphere 1 Γ →
          Γ ⊆ doublePointSet (Subtype.val ∘ ⇑D) D.domain →
          Disjoint Γ (Subtype.val '' BdM) →
          IsClosed (doublePointSet (Subtype.val ∘ ⇑D) D.domain \ Γ) →
          ∃ C₀ C₁ : Set Plane,
            IsPLSphere 1 C₀ ∧ IsPLSphere 1 C₁ ∧ Disjoint C₀ C₁ ∧
            C₀ ⊆ interior D.domain ∧ C₁ ⊆ interior D.domain ∧
            D.domain ∩ (Subtype.val ∘ ⇑D) ⁻¹' Γ = C₀ ∪ C₁ ∧
            IsPLHomeomorphOn (Subtype.val ∘ ⇑D) C₀ Γ ∧
            IsPLHomeomorphOn (Subtype.val ∘ ⇑D) C₁ Γ := by
  let _ := combinatorialChartedSpace L hL
  intro D κ hκ hloc hfiber BdM hproper hnormal Γ hΓ hΓD hΓBd hrest
  have hnot := not_connected_actual_euclidean_preimage L hL horL
    D κ hκ hloc hfiber hproper hnormal hΓ hΓD hΓBd hrest
  have hFpl : IsPiecewiseAffineOn (Subtype.val ∘ ⇑D) D.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn L hL D.domain D.toFun D.isPLOn
  have hlocF : IsLocallyInjective (D.domain.domRestrict (Subtype.val ∘ ⇑D)) := by
    apply Covering.isLocallyInjective_domRestrict_iff.mpr
    intro x hx
    obtain ⟨U, hU, hinj⟩ := hloc x hx
    exact ⟨U, hU, fun a ha b hb hab => hinj ha hb (Subtype.ext hab)⟩
  have hcardF : ∀ y, (D.domain ∩ (Subtype.val ∘ ⇑D) ⁻¹' {y}).encard ≤ 2 :=
    fiber_card_postcomp_injective D.domain (⇑D) Subtype.val Subtype.val_injective hfiber
  rcases PLDoubleCircleSplit.connected_or_two_actual_pl_circles D.domainData.isPolyhedron
      hFpl hlocF hcardF hΓ hΓD with hconn | hsplit
  · exact False.elim (hnot hconn)
  obtain ⟨C₀, C₁, hC₀, hC₁, hCC, hC₀P, hC₁P, hpre, h₀, h₁⟩ := hsplit
  have hint : D.domain ∩ (Subtype.val ∘ ⇑D) ⁻¹' Γ ⊆ interior D.domain := by
    intro x hx
    apply (mem_interior_iff_notMem_frontier hx.1).mpr
    intro hxf
    have hxB : D x ∈ BdM := (hproper.superset hxf).2
    exact Set.disjoint_left.mp hΓBd hx.2 ⟨D x, hxB, rfl⟩
  exact ⟨C₀, C₁, hC₀, hC₁, hCC,
    fun x hx => hint (hpre.symm.subset (Or.inl hx)),
    fun x hx => hint (hpre.symm.subset (Or.inr hx)), hpre, h₀, h₁⟩

end RauzyN4.AnnularEuclideanCircleSplit

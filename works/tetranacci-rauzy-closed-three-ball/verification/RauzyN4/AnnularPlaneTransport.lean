import RauzyN4.PinnedLoopCompatible

/-!
Actual linear source-coordinate transport between the Euclidean source
plane used by FiniteSurfaceMap and the product plane used by the annular
orientation construction.  Fibers, double values and chart-restricted
crossings are transported by the literal bijection.
-/
noncomputable section
open Set Topology Classical Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularPlaneTransport
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

noncomputable def euclideanToPlane : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

theorem linear_image_pl
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) {P : Set E} (hP : IsPolyhedron P) :
    IsPLHomeomorphOn e P (e '' P) := by
  have hpw := isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    (hpw.mono_of_isPolyhedron hP (subset_univ P)) e.injective.injOn.bijOn_image

theorem inter_preimage_transport
    {X Y Z : Type*} (e : X ≃ Y) (P : Set X) (f : X → Z) (T : Set Z) :
    (e '' P) ∩ (f ∘ e.symm) ⁻¹' T = e '' (P ∩ f ⁻¹' T) := by
  apply Subset.antisymm
  · rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    change f (e.symm (e x)) ∈ T at hy
    rw [e.symm_apply_apply] at hy
    exact hy
  · rintro y ⟨x, ⟨hx, hxf⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    change f (e.symm (e x)) ∈ T
    rw [e.symm_apply_apply]
    exact hxf

theorem doublePointSet_transport
    {X Y Z : Type*} (e : X ≃ Y) (P : Set X) (f : X → Z) :
    doublePointSet (f ∘ e.symm) (e '' P) = doublePointSet f P := by
  apply Subset.antisymm
  · rintro z ⟨a, ⟨x, hx, rfl⟩, b, ⟨y, hy, rfl⟩, hab, haz, hbz⟩
    exact ⟨x, hx, y, hy, fun h => hab (congrArg e h),
      by simpa only [Function.comp_apply, e.symm_apply_apply] using haz,
      by simpa only [Function.comp_apply, e.symm_apply_apply] using hbz⟩
  · rintro z ⟨x, hx, y, hy, hxy, hxz, hyz⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩,
      fun h => hxy (e.injective h),
      by simpa only [Function.comp_apply, e.symm_apply_apply] using hxz,
      by simpa only [Function.comp_apply, e.symm_apply_apply] using hyz⟩

theorem fiber_card_transport
    {X Y Z : Type*} (e : X ≃ Y) (P : Set X) (f : X → Z) (z : Z) :
    ((e '' P) ∩ (f ∘ e.symm) ⁻¹' {z}).encard = (P ∩ f ⁻¹' {z}).encard := by
  rw [inter_preimage_transport]
  exact e.injective.injOn.encard_image

theorem isLocallyInjective_transport
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : X ≃ₜ Y) (P : Set X) (f : X → Z)
    (hloc : ∀ x ∈ P, ∃ U ∈ 𝓝[P] x, InjOn f U) :
    IsLocallyInjective ((e '' P).domRestrict (f ∘ e.symm)) := by
  apply Covering.isLocallyInjective_domRestrict_iff.mpr
  intro y hy
  have hyP : e.symm y ∈ P := by
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [e.symm_apply_apply] using hx
  obtain ⟨U, hU, hinj⟩ := hloc (e.symm y) hyP
  have hmaps : MapsTo e.symm (e '' P) P := by
    rintro z ⟨x, hx, rfl⟩
    simpa only [e.symm_apply_apply] using hx
  have hnhds : e.symm ⁻¹' U ∈ 𝓝[e '' P] y :=
    (e.symm.continuous.continuousOn y hy).tendsto_nhdsWithin hmaps hU
  refine ⟨e.symm ⁻¹' U, hnhds, ?_⟩
  intro a ha b hb hab
  exact e.symm.injective (hinj ha hb hab)

theorem fiber_card_postcomp_injective
    {X Y Z : Type*} (P : Set X) (f : X → Y) (v : Y → Z) (hv : Function.Injective v)
    (hcard : ∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2) :
    ∀ z, (P ∩ (v ∘ f) ⁻¹' {z}).encard ≤ 2 := by
  intro z
  by_cases hn : (P ∩ (v ∘ f) ⁻¹' {z}).Nonempty
  · obtain ⟨a, ha, haz⟩ := hn
    have heq : P ∩ (v ∘ f) ⁻¹' {z} = P ∩ f ⁻¹' {f a} := by
      apply Subset.antisymm
      · rintro x ⟨hx, hxf⟩
        exact ⟨hx, hv (hxf.trans haz.symm)⟩
      · rintro x ⟨hx, hxa⟩
        refine ⟨hx, ?_⟩
        change v (f x) = z
        rw [show f x = f a from hxa]
        exact haz
    rw [heq]
    exact hcard (f a)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.encard_empty]
    exact bot_le

theorem doubleCrossing_precomp_in_chart
    {U V F M : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M]
    {P : Set U} {Q : Set V} {φ : V → U} (hφ : IsPLHomeomorphOn φ Q P)
    {f : U → M} {e : OpenPartialHomeomorph M F} {y : M}
    (hcross : HasPLDoubleCrossingAt (e ∘ f) (P ∩ f ⁻¹' e.source) (e y)) :
    HasPLDoubleCrossingAt (e ∘ (f ∘ φ))
      (Q ∩ (f ∘ φ) ⁻¹' e.source) (e y) := by
  have hbij : BijOn φ (Q ∩ (f ∘ φ) ⁻¹' e.source) (P ∩ f ⁻¹' e.source) := by
    refine ⟨fun x hx => ⟨hφ.bijOn.mapsTo hx.1, hx.2⟩,
      hφ.bijOn.injOn.mono inter_subset_left, ?_⟩
    rintro z ⟨hzP, hze⟩
    obtain ⟨x, hxQ, rfl⟩ := hφ.bijOn.surjOn hzP
    exact ⟨x, ⟨hxQ, hze⟩, rfl⟩
  exact hcross.precomp_bijOn_of_isPLHomeomorphOn hφ hbij
    inter_subset_left inter_subset_left (fun x hx hxe => ⟨hx, hxe.2⟩)

end RauzyN4.AnnularPlaneTransport

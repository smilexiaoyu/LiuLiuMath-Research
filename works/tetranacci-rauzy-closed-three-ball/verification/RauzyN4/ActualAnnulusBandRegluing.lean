import RauzyN4.ActualAnnulusLongitudinalProduct

/-!
The actual longitudinal product restricts to every chosen closed
middle band of the centered product.  The early surface band is
triangulated internally, and its entire boundary wall maps to the
same two specified centered-product faces.  This includes the quarter
band used by the actual open-cover construction.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualCenteredAnnulusProduct.Data

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

private theorem circle_polyhedron : IsPolyhedron Circle := by
  have hC : IsPLSphere 1 Circle := by
    change IsPLSphere 1 (stdSimplexBoundary 2)
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  exact hC.isPolyhedron

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C}

theorem longitudinal_subcylinder_image (P : Data S) {V : Set ℝ} (hV : V ⊆ I) :
    P.longitudinalMap '' ((P.earlyParameter '' (Circle ×ˢ V)) ×ˢ I) =
      P.map '' (P.surface.space ×ˢ V) := by
  apply Subset.antisymm
  · rintro y ⟨⟨x, u⟩, ⟨⟨⟨z, w⟩, ⟨hz, hw⟩, hzx⟩, hu⟩, hxy⟩
    exact ⟨(P.parameter (z, u), w), ⟨P.parameter_product.bijOn.mapsTo ⟨hz, hu⟩, hw⟩,
      (P.longitudinal_parameter hz (hV hw) hu).symm.trans
        ((congrArg (fun a => P.longitudinalMap (a, u)) hzx).trans hxy)⟩
  · rintro y ⟨⟨x, w⟩, ⟨hx, hw⟩, hxy⟩
    obtain ⟨⟨z, u⟩, ⟨hz, hu⟩, hzx⟩ := P.parameter_product.bijOn.surjOn hx
    exact ⟨(P.earlyParameter (z, w), u), ⟨⟨(z, w), ⟨hz, hw⟩, rfl⟩, hu⟩,
      (P.longitudinal_parameter hz (hV hw) hu).trans
        ((congrArg (fun a => P.map (a, w)) hzx).trans hxy)⟩

theorem longitudinal_subcylinder_upper_image (P : Data S) {V : Set ℝ} (hV : V ⊆ I) :
    P.longitudinalMap '' ((P.earlyParameter '' (Circle ×ˢ V)) ×ˢ {(1 : ℝ)}) =
      P.lateParameter '' (Circle ×ˢ V) := by
  apply Subset.antisymm
  · rintro y ⟨⟨x, u⟩, ⟨⟨⟨z, w⟩, ⟨hz, hw⟩, hzx⟩, hu⟩, hxy⟩
    have hu1 : u = 1 := hu
    exact ⟨(z, w), ⟨hz, hw⟩,
      (P.longitudinal_upper_pointwise hz (hV hw)).symm.trans
        ((congrArg P.longitudinalMap (Prod.ext hzx hu1.symm)).trans hxy)⟩
  · rintro y ⟨⟨z, w⟩, ⟨hz, hw⟩, hzy⟩
    exact ⟨(P.earlyParameter (z, w), 1), ⟨⟨(z, w), ⟨hz, hw⟩, rfl⟩, rfl⟩,
      (P.longitudinal_upper_pointwise hz (hV hw)).trans hzy⟩

def earlyBandParameter (P : Data S) (a b : ℝ) : (Fin 3 → ℝ) × ℝ → E :=
  fun p => P.earlyParameter (p.1, ActualMeridianBandStrips.height a b p.2)

theorem early_band_product (P : Data S) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsPLHomeomorphOn (P.earlyBandParameter a b) Cylinder
      (P.earlyParameter '' (Circle ×ˢ Icc a b)) := by
  have ht : IsPLHomeomorphOn (ActualMeridianBandStrips.height a b) I (Icc a b) :=
    isPLHomeomorphOn_mul_add_Icc (m := b - a) (c := a)
      (a := 0) (b := 1) (a' := a) (b' := b) (sub_pos.mpr hab) (by ring) (by ring)
  exact (circle_polyhedron.isPLHomeomorphOn_id.prodMap ht).trans
    (P.early_product.restrict (circle_polyhedron.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono subset_rfl (fun _ h => ⟨ha.trans h.1, h.2.trans hb⟩)))

theorem longitudinal_middle_product (P : Data S) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsPLHomeomorphOn P.longitudinalMap
      ((P.earlyParameter '' (Circle ×ˢ Icc a b)) ×ˢ I)
      (P.map '' (P.surface.space ×ˢ Icc a b)) := by
  have hV : Icc a b ⊆ I := fun _ h => ⟨ha.trans h.1, h.2.trans hb⟩
  have hpoly : IsPolyhedron (P.earlyParameter '' (Circle ×ˢ Icc a b)) :=
    (P.early_product.restrict (circle_polyhedron.prod isHPolytope_Icc.isPolyhedron)
      (prod_mono subset_rfl hV)).isPiecewiseAffineOn.isPolyhedron_image
        (circle_polyhedron.prod isHPolytope_Icc.isPolyhedron)
  have hsource : P.earlyParameter '' (Circle ×ˢ Icc a b) ⊆ S.trace0.space := by
    rintro y ⟨p, hp, rfl⟩
    exact P.early_product.bijOn.mapsTo ⟨hp.1, hV hp.2⟩
  have h := P.longitudinal_product.restrict
    (hpoly.prod isHPolytope_Icc.isPolyhedron) (prod_mono hsource subset_rfl)
  exact P.longitudinal_subcylinder_image hV ▸ h

private theorem early_band_boundary_image (P : Data S) (a b : ℝ) :
    P.earlyBandParameter a b '' (Circle ×ˢ ({0, 1} : Set ℝ)) =
      P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) := by
  apply Subset.antisymm
  · rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, hzy⟩
    rcases ht with h0 | h1
    · have ht0 : t = 0 := h0
      refine ⟨(z, a), ⟨hz, Or.inl rfl⟩, ?_⟩
      change P.earlyParameter (z, ActualMeridianBandStrips.height a b t) = y at hzy
      rwa [ht0, ActualMeridianBandStrips.height_zero] at hzy
    · have ht1 : t = 1 := h1
      refine ⟨(z, b), ⟨hz, Or.inr rfl⟩, ?_⟩
      change P.earlyParameter (z, ActualMeridianBandStrips.height a b t) = y at hzy
      rwa [ht1, ActualMeridianBandStrips.height_one] at hzy
  · rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, hzy⟩
    rcases ht with ha | hb
    · have hta : t = a := ha
      refine ⟨(z, 0), ⟨hz, Or.inl rfl⟩, ?_⟩
      change P.earlyParameter (z, ActualMeridianBandStrips.height a b 0) = y
      rw [ActualMeridianBandStrips.height_zero, ← hta]
      exact hzy
    · have htb : t = b := hb
      refine ⟨(z, 1), ⟨hz, Or.inr rfl⟩, ?_⟩
      change P.earlyParameter (z, ActualMeridianBandStrips.height a b 1) = y
      rw [ActualMeridianBandStrips.height_one, ← htb]
      exact hzy

/-- The early face of the chosen middle block is an internally
constructed actual finite surface.  The complete boundary wall uses
the unchanged longitudinal map and the same two centered-product
faces, so it can be glued pointwise to the solved remainder. -/
theorem exists_actual_band_product (P : Data S) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ (K : Geometry.SimplicialComplex ℝ E) (hKfin : K.faces.Finite),
      letI : Finite K.faces := hKfin.to_subtype
      K.space = P.earlyParameter '' (Circle ×ˢ Icc a b) ∧
      IsCombinatorialManifoldWithBoundary 2 K ∧
      IsPLHomeomorphOn (P.earlyBandParameter a b) Cylinder K.space ∧
      (boundaryComplex 2 K).space = P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) ∧
      IsPLHomeomorphOn P.longitudinalMap (K.space ×ˢ I)
        (P.map '' (P.surface.space ×ˢ Icc a b)) ∧
      (∀ x ∈ K.space, P.longitudinalMap (x, 0) = x) ∧
      P.longitudinalMap '' (K.space ×ˢ {(1 : ℝ)}) =
        P.lateParameter '' (Circle ×ˢ Icc a b) ∧
      IsPLHomeomorphOn P.longitudinalMap ((boundaryComplex 2 K).space ×ˢ I)
        (P.map '' (P.surface.space ×ˢ ({a, b} : Set ℝ))) := by
  have hV : Icc a b ⊆ I := fun _ h => ⟨ha.trans h.1, h.2.trans hb⟩
  have hprod := P.early_band_product ha hab hb
  have hpoly : IsPolyhedron (P.earlyParameter '' (Circle ×ˢ Icc a b)) := by
    rw [← hprod.image_eq]
    exact hprod.isPiecewiseAffineOn.isPolyhedron_image
      (circle_polyhedron.prod isHPolytope_Icc.isPolyhedron)
  obtain ⟨K, hKfin, hKspace⟩ := hpoly.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  letI : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  have hpK : IsPLHomeomorphOn (P.earlyBandParameter a b) Cylinder K.space := hKspace.symm ▸ hprod
  obtain ⟨hK, hKbd⟩ := PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hpK
  have hbd : (boundaryComplex 2 K).space =
      P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) :=
    hKbd.trans (early_band_boundary_image P a b)
  have hg : IsPLHomeomorphOn P.longitudinalMap (K.space ×ˢ I)
      (P.map '' (P.surface.space ×ˢ Icc a b)) := by
    rw [hKspace]
    exact P.longitudinal_middle_product ha hab hb
  have hKI : K.space ⊆ S.trace0.space := by
    rw [hKspace]
    rintro y ⟨p, hp, rfl⟩
    exact P.early_product.bijOn.mapsTo ⟨hp.1, hV hp.2⟩
  have hpair : ({a, b} : Set ℝ) ⊆ I := by
    intro t ht
    rcases ht with ht | ht
    · exact (show t = a from ht).symm ▸ ⟨ha, hab.le.trans hb⟩
    · exact (show t = b from ht).symm ▸ ⟨ha.trans hab.le, hb⟩
  have hwall := hg.restrict
    ((isPolyhedron_space (boundaryComplex 2 K)).prod isHPolytope_Icc.isPolyhedron)
    (prod_mono (boundaryComplex_space_subset 2 K) subset_rfl)
  have hwallimage : P.longitudinalMap '' ((boundaryComplex 2 K).space ×ˢ I) =
      P.map '' (P.surface.space ×ˢ ({a, b} : Set ℝ)) := by
    rw [hbd]
    exact P.longitudinal_subcylinder_image hpair
  refine ⟨K, hKfin, hKspace, hK, hpK, hbd, hg,
    fun _ hx => P.longitudinal_lower (hKI hx), ?_, hwallimage ▸ hwall⟩
  rw [hKspace]
  exact P.longitudinal_subcylinder_upper_image hV

end RauzyN4.ActualCenteredAnnulusProduct.Data

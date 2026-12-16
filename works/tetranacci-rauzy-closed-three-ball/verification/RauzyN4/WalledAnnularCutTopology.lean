import RauzyN4.WalledAnnularCutGeometry
import RauzyN4.ActualAnnulusHomologyTransfer
import RauzyN4.ActualCurveProductTopology
import RauzyN4.AnnularCutConnectedness

/-!
The literal product and cut spaces used by the annular hierarchy.
The outer finite complements are constructed internally; the actual
quarter cuts are exactly those already returned by the geometric
producer.  Connectedness of the actual late cut joins the two actual
annular seam faces and hence connects the same three-dimensional cut.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledAnnularCutTopology

open AnnularPrismClosedCut ActualSurfaceProductTopology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

abbrev E3 := WalledSurfaceCobordism.E3
local instance : DecidableEq E3 := Classical.decEq _

abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
abbrev I : Set ℝ := Icc (0 : ℝ) 1
abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I
abbrev CircleComplex := WalledAnnularCutGeometry.circleComplex

theorem circle_space : CircleComplex.space = Circle := simplexBoundary_stdVertices_space 1
theorem circle_finite : CircleComplex.faces.Finite := simplexBoundary_faces_finite _ _
theorem circle_sphere : IsPLSphere 1 CircleComplex.space := isPLSphere_simplexBoundary_std 1

variable {D : WalledSurfaceCobordism.Data} {U : Set E3}
  {f : (Fin 3 → ℝ) × ℝ → E3}
  {C : RelativeAnnulusCutCore.Data D.carrier (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {P : ActualCenteredAnnulusProduct.Data S}

theorem early_product : IsPLHomeomorphOn P.earlyParameter
    (CircleComplex.space ×ˢ I) S.trace0.space := by
  rw [circle_space]
  exact P.early_product

theorem late_product : IsPLHomeomorphOn P.lateParameter
    (CircleComplex.space ×ˢ I) S.trace1.space := by
  rw [circle_space]
  exact P.late_product

theorem parameter_product : IsPLHomeomorphOn P.parameter
    (CircleComplex.space ×ˢ I) P.surface.space := by
  rw [circle_space]
  exact P.parameter_product

def parameterHomeomorph (P : ActualCenteredAnnulusProduct.Data S) :
    (CircleComplex.space × unitInterval) ≃ₜ P.surface.space :=
  (Homeomorph.Set.prod CircleComplex.space I).symm.trans (parameter_product (P := P)).homeomorph

def neighborhood_subset : C.neighborhood.space ⊆ D.carrier.space :=
  fun _ hx => (C.neighborhood_region hx).1

def targetProduct (P : ActualCenteredAnnulusProduct.Data S) :
    (P.surface.space × unitInterval) ≃ₜ
      (((↑) : D.carrier.space → E3) ⁻¹' C.neighborhood.space) :=
  productWithinHomeomorph D.carrier P.surface P.product neighborhood_subset

def earlyProduct (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) :
    (CircleComplex.space × unitInterval) ≃ₜ
      (((↑) : D.early.space → E3) ⁻¹' S.trace0.space) :=
  productWithinHomeomorph D.early CircleComplex (early_product (P := P)) h0

def lateProduct (P : ActualCenteredAnnulusProduct.Data S)
    (h1 : S.trace1.space ⊆ D.late.space) :
    (CircleComplex.space × unitInterval) ≃ₜ
      (((↑) : D.late.space → E3) ⁻¹' S.trace1.space) :=
  productWithinHomeomorph D.late CircleComplex (late_product (P := P)) h1

def earlyCircle (P : ActualCenteredAnnulusProduct.Data S) : Set E3 :=
  P.parameter '' (Circle ×ˢ {(0 : ℝ)})

theorem earlyCircle_parameter (P : ActualCenteredAnnulusProduct.Data S) :
    IsPLHomeomorphOn (fun z => P.parameter (z, 0)) Circle (earlyCircle P) := by
  have hC : IsPolyhedron Circle := circle_space ▸ circle_sphere.isPolyhedron
  exact (hC.isPLHomeomorphOn_prod_const (0 : ℝ)).trans
    (P.parameter_product.restrict (hC.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
      (by
        intro p hp
        exact ⟨hp.1, (show p.2 = 0 from hp.2).symm ▸ ⟨le_rfl, zero_le_one⟩⟩))

theorem earlyCircle_sphere (P : ActualCenteredAnnulusProduct.Data S) :
    IsPLSphere 1 (earlyCircle P) :=
  (circle_space ▸ circle_sphere).of_isPLHomeomorphOn (earlyCircle_parameter P)

theorem earlyCircle_subset_trace (P : ActualCenteredAnnulusProduct.Data S) :
    earlyCircle P ⊆ S.trace0.space := by
  rintro x ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
  have ht0 : t = 0 := ht
  subst t
  have hx := P.early_product.bijOn.mapsTo
    (show (z, (1 / 2 : ℝ)) ∈ Cylinder from ⟨hz, by norm_num⟩)
  change P.map (P.parameter (z, 0), 1 / 2) ∈ S.trace0.space at hx
  rwa [P.middle _ (P.parameter_product.bijOn.mapsTo ⟨hz, by norm_num⟩)] at hx

theorem early_core_trace (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space) :
    P.surface.space ∩ D.early.space = earlyCircle P := by
  apply Subset.antisymm
  · rintro x ⟨hxP, hxE⟩
    obtain ⟨⟨z, u⟩, ⟨hz, hu⟩, hzx⟩ := P.parameter_product.bijOn.surjOn hxP
    have hpbd : P.parameter (z, u) ∈ (boundaryComplex 3 D.carrier).space :=
      hzx.symm ▸ D.early_boundary hxE
    rcases (P.parameter_proper _ ⟨hz, hu⟩).mp hpbd with hu0 | hu1
    · exact ⟨(z, u), ⟨hz, hu0⟩, hzx⟩
    · have hxL : x ∈ D.late.space := by
        apply h1
        apply ActualAnnulusHomologyTransfer.lateCircle_subset_trace P
        exact ⟨(z, u), ⟨hz, hu1⟩, hzx⟩
      exact False.elim (Set.disjoint_left.mp D.disjoint_faces hxE hxL)
  · intro x hx
    refine ⟨?_, h0 (earlyCircle_subset_trace P hx)⟩
    obtain ⟨p, hp, rfl⟩ := hx
    exact P.parameter_product.bijOn.mapsTo
      ⟨hp.1, (show p.2 = 0 from hp.2).symm ▸ ⟨le_rfl, zero_le_one⟩⟩

theorem neighborhood_early_trace (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space) :
    C.neighborhood.space ∩ D.early.space = S.trace0.space := by
  apply Subset.antisymm
  · rintro x ⟨hxW, hxE⟩
    rcases S.trace_union.subset (C.boundary_trace.subset ⟨hxW, D.early_boundary hxE⟩) with hx0 | hx1
    · exact hx0
    · exact False.elim (Set.disjoint_left.mp D.disjoint_faces hxE (h1 hx1))
  · intro x hx
    exact ⟨boundaryComplex_space_subset 3 C.neighborhood (S.trace0_boundary hx).1, h0 hx⟩

theorem early_product_trace (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space) :
    (ContinuousMap.inclusion D.early_subset) ⁻¹'
        (((↑) : D.carrier.space → E3) ⁻¹' C.neighborhood.space) =
      ((↑) : D.early.space → E3) ⁻¹' S.trace0.space := by
  ext x
  exact ⟨fun hx => (neighborhood_early_trace P h0 h1).subset ⟨hx, x.property⟩,
    fun hx => ((neighborhood_early_trace P h0 h1).symm.subset hx).1⟩

theorem early_product_commutes (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) (p : CircleComplex.space × unitInterval) :
    ContinuousMap.inclusion D.early_subset (earlyProduct P h0 p) =
      (targetProduct P (parameterHomeomorph P (p.1, 0), p.2) : D.carrier.space) := by
  apply Subtype.ext
  rfl

theorem target_midlevel (P : ActualCenteredAnnulusProduct.Data S) :
    level (targetProduct P) (1 / 2) =
      ((↑) : D.carrier.space → E3) ⁻¹' P.surface.space := by
  unfold targetProduct
  rw [← preimage_productLevel D.carrier P.surface P.product neighborhood_subset
    (show (1 / 2 : ℝ) ∈ I by norm_num)]
  apply congrArg (fun V : Set E3 => ((↑) : D.carrier.space → E3) ⁻¹' V)
  apply Subset.antisymm
  · rintro x ⟨⟨a, t⟩, ⟨ha, ht⟩, hax⟩
    have ht' : t = 1 / 2 := ht
    have he : a = x := (P.middle a ha).symm.trans (ht' ▸ hax)
    exact he ▸ ha
  · intro x hx
    exact ⟨(x, (1 / 2 : ℝ)), ⟨hx, rfl⟩, P.middle x hx⟩

private theorem horizontal_mid_image (P : ActualCenteredAnnulusProduct.Data S)
    {u : ℝ} (hu : u ∈ I) :
    (fun p : (Fin 3 → ℝ) × ℝ => P.map (P.parameter (p.1, u), p.2)) ''
      (CircleComplex.space ×ˢ {(1 / 2 : ℝ)}) = P.parameter '' (Circle ×ˢ {u}) := by
  rw [circle_space]
  apply Subset.antisymm
  · rintro x ⟨⟨z, t⟩, ⟨hz, ht⟩, hzx⟩
    have ht' : t = 1 / 2 := ht
    refine ⟨(z, u), ⟨hz, rfl⟩, ?_⟩
    exact (P.middle (P.parameter (z, u)) (P.parameter_product.bijOn.mapsTo
      (show (z, u) ∈ Cylinder from ⟨hz, hu⟩))).symm.trans (ht' ▸ hzx)
  · rintro x ⟨⟨z, t⟩, ⟨hz, ht⟩, hzx⟩
    have ht' : t = u := ht
    refine ⟨(z, (1 / 2 : ℝ)), ⟨hz, rfl⟩, ?_⟩
    exact (P.middle (P.parameter (z, u)) (P.parameter_product.bijOn.mapsTo
      (show (z, u) ∈ Cylinder from ⟨hz, hu⟩))).trans (ht' ▸ hzx)

theorem early_midlevel (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) :
    level (earlyProduct P h0) (1 / 2) =
      ((↑) : D.early.space → E3) ⁻¹' earlyCircle P := by
  unfold earlyProduct
  rw [← preimage_productLevel D.early CircleComplex (early_product (P := P)) h0
    (show (1 / 2 : ℝ) ∈ I by norm_num)]
  exact congrArg (fun V : Set E3 => ((↑) : D.early.space → E3) ⁻¹' V)
    (horizontal_mid_image P (show (0 : ℝ) ∈ I by norm_num))

theorem late_midlevel (P : ActualCenteredAnnulusProduct.Data S)
    (h1 : S.trace1.space ⊆ D.late.space) :
    level (lateProduct P h1) (1 / 2) =
      ((↑) : D.late.space → E3) ⁻¹' ActualAnnulusHomologyTransfer.lateCircle P := by
  unfold lateProduct
  rw [← preimage_productLevel D.late CircleComplex (late_product (P := P)) h1
    (show (1 / 2 : ℝ) ∈ I by norm_num)]
  exact congrArg (fun V : Set E3 => ((↑) : D.late.space → E3) ⁻¹' V)
    (horizontal_mid_image P (show (1 : ℝ) ∈ I by norm_num))

theorem preconnected_relative_complement {K J : Set E3}
    (h : IsPreconnected (K \ J)) : IsPreconnected (((↑) : K → E3) ⁻¹' J)ᶜ := by
  letI : PreconnectedSpace ↥(K \ J) := Subtype.preconnectedSpace h
  let q : ↥(K \ J) → K := fun x => ⟨x.val, x.property.1⟩
  have hq : Continuous q := continuous_subtype_val.subtype_mk _
  have hr : range q = (((↑) : K → E3) ⁻¹' J)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property.2
    · intro hx
      exact ⟨⟨x.val, x.property, hx⟩, rfl⟩
  rw [← hr]
  exact isPreconnected_range hq

structure Data (G : WalledAnnularCutGeometry.Data P (1 / 4) (3 / 4)) where
  earlyOuter : ActualCurveProductCut.Data D.early CircleComplex P.earlyParameter 0 1
  lateOuter : ActualCurveProductCut.Data D.late CircleComplex P.lateParameter 0 1
  outer : ActualSurfaceProductCut.Data D.carrier P.surface P.map 0 1

theorem exists_actual_outer_cuts
    (G : WalledAnnularCutGeometry.Data P (1 / 4) (3 / 4))
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space)
    (h0b : Disjoint S.trace0.space (boundaryComplex 2 D.early).space)
    (h1b : Disjoint S.trace1.space (boundaryComplex 2 D.late).space) : Nonempty (Data G) := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite D.late.faces := D.finite_late.to_subtype
  letI : Finite P.surface.faces := P.finite_surface.to_subtype
  letI : Finite CircleComplex.faces := circle_finite.to_subtype
  have hC : IsCombinatorialManifold 1 CircleComplex := circle_sphere.isCombinatorialManifold
  obtain ⟨A⟩ := ActualCurveProductCut.exists_actual_middle_cut
    D.early D.early_manifold CircleComplex hC early_product h0 h0b
      (a := 0) (b := 1) le_rfl le_rfl zero_lt_one
  obtain ⟨B⟩ := ActualCurveProductCut.exists_actual_middle_cut
    D.late D.late_manifold CircleComplex hC late_product h1 h1b
      (a := 0) (b := 1) le_rfl le_rfl zero_lt_one
  obtain ⟨T⟩ := ActualSurfaceProductCut.exists_actual_middle_cut
    D.carrier D.manifold P.surface P.surface_manifold P.product neighborhood_subset
      P.original_boundary (a := 0) (b := 1) le_rfl le_rfl zero_lt_one
  exact ⟨⟨A, B, T⟩⟩

namespace Data

variable {G : WalledAnnularCutGeometry.Data P (1 / 4) (3 / 4)} (T : Data G)

def earlyTopology : ActualCurveProductTopology.Data D.early CircleComplex P.earlyParameter :=
  ⟨T.earlyOuter, G.earlyCut⟩

def lateTopology : ActualCurveProductTopology.Data D.late CircleComplex P.lateParameter :=
  ⟨T.lateOuter, G.lateCut⟩

def complement : Set D.carrier.space := ((↑) : D.carrier.space → E3) ⁻¹' T.outer.remainder.space

theorem complement_closed : IsClosed T.complement := by
  letI : Finite T.outer.remainder.faces := T.outer.finite_remainder.to_subtype
  exact (isPolyhedron_space T.outer.remainder).isClosed.preimage continuous_subtype_val

theorem outer_space : T.outer.neighborhood.space = C.neighborhood.space :=
  T.outer.neighborhood_space.trans P.product.image_eq

theorem complement_cover : T.complement ∪
    (((↑) : D.carrier.space → E3) ⁻¹' C.neighborhood.space) = univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  rcases T.outer.union_eq.symm.subset x.property with hx | hx
  · exact Or.inr (T.outer_space.subset hx)
  · exact Or.inl hx

theorem outer_seam : T.outer.neighborhood.space ∩ T.outer.remainder.space =
    P.map '' (P.surface.space ×ˢ ({0, 1} : Set ℝ)) := by
  letI : Finite P.surface.faces := P.finite_surface.to_subtype
  exact ActualSurfaceProductSeams.actual_seam_eq_end_faces P.surface_manifold T.outer
    P.product P.original_boundary le_rfl le_rfl zero_le_one

theorem complement_end_trace (p : P.surface.space × unitInterval) :
    (targetProduct P p : D.carrier.space) ∈ T.complement ↔ p.2 = 0 ∨ p.2 = 1 := by
  change P.map (p.1.val, p.2.val) ∈ T.outer.remainder.space ↔ _
  constructor
  · intro hx
    have hxW : P.map (p.1.val, p.2.val) ∈ T.outer.neighborhood.space := by
      rw [T.outer_space]
      exact P.product.bijOn.mapsTo ⟨p.1.property, p.2.property⟩
    obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, hval⟩ := T.outer_seam.subset ⟨hxW, hx⟩
    have htI : t ∈ I := by
      rcases ht with h0 | h1
      · exact (show t = 0 from h0).symm ▸ ⟨le_rfl, zero_le_one⟩
      · exact (show t = 1 from h1).symm ▸ ⟨zero_le_one, le_rfl⟩
    have hp := P.product.bijOn.injOn ⟨ha, htI⟩ ⟨p.1.property, p.2.property⟩ hval
    have htime : t = (p.2 : ℝ) := congrArg Prod.snd hp
    rw [htime] at ht
    exact ht.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))
  · intro hp
    have ht : (p.2 : ℝ) ∈ ({0, 1} : Set ℝ) :=
      hp.elim (fun h => Or.inl (congrArg Subtype.val h))
        (fun h => Or.inr (congrArg Subtype.val h))
    exact (T.outer_seam.symm.subset ⟨(p.1.val, p.2.val), ⟨p.1.property, ht⟩, rfl⟩).2

include T in
theorem remainder_preimage : ((↑) : D.carrier.space → E3) ⁻¹' G.cut.remainder.space =
    (band (targetProduct P) (1 / 4) (3 / 4))ᶜ := by
  letI : Finite P.surface.faces := P.finite_surface.to_subtype
  exact preimage_actual_remainder D.carrier P.surface P.product neighborhood_subset G.cut
    T.complement_closed T.complement_cover T.complement_end_trace
    (by norm_num) (by norm_num) (by norm_num)

def remainderHomeomorph : G.cut.remainder.space ≃ₜ
    ↥((band (targetProduct P) (1 / 4) (3 / 4))ᶜ) :=
  (ClosedCutCarrierIdentification.subspaceHomeomorph G.cut.remainder_subset).trans
    (Homeomorph.setCongr T.remainder_preimage)

/-- The actual late horizontal cut is a connected bridge between the
two connected annular seam faces of the same three-dimensional cut. -/
theorem remainder_connected_of_late_connected
    (hlate : IsConnected G.lateCut.remainder.space) :
    IsConnected G.cut.remainder.space := by
  letI : Finite G.cut.remainder.faces := G.cut.finite_remainder.to_subtype
  letI : Finite G.cut.neighborhood.faces := G.cut.finite_neighborhood.to_subtype
  letI : Finite P.surface.faces := P.finite_surface.to_subtype
  have hC : IsConnected Circle := circle_space ▸ circle_sphere.isConnected
  have hA : IsConnected P.surface.space := by
    rw [← P.parameter_product.image_eq]
    exact (hC.prod (isConnected_Icc zero_le_one)).image P.parameter
      P.parameter_product.isPiecewiseAffineOn.continuousOn
  let L := P.map '' (P.surface.space ×ˢ {(1 / 4 : ℝ)})
  let R := P.map '' (P.surface.space ×ˢ {(3 / 4 : ℝ)})
  have hconn (t : ℝ) (ht : t ∈ I) :
      IsConnected (P.map '' (P.surface.space ×ˢ {t})) :=
    (hA.prod isConnected_singleton).image P.map
      (P.product.isPiecewiseAffineOn.continuousOn.mono
        (by intro p hp; exact ⟨hp.1, (show p.2 = t from hp.2).symm ▸ ht⟩))
  have hseam : G.cut.neighborhood.space ∩ G.cut.remainder.space = L ∪ R := by
    rw [ActualSurfaceProductSeams.actual_seam_eq_end_faces P.surface_manifold G.cut
      P.product P.original_boundary (by norm_num) (by norm_num) (by norm_num)]
    change P.map '' (P.surface.space ×ˢ ({1 / 4, 3 / 4} : Set ℝ)) = _
    rw [← singleton_union, prod_union, image_union]
  have hLR : L ⊆ G.cut.remainder.space := fun _ hx =>
    (hseam.symm.subset (Or.inl hx)).2
  have hRR : R ⊆ G.cut.remainder.space := fun _ hx =>
    (hseam.symm.subset (Or.inr hx)).2
  obtain ⟨z, hz⟩ := hC.nonempty
  have hpoint (t : ℝ) (ht : t ∈ ({1 / 4, 3 / 4} : Set ℝ)) :
      P.map (P.parameter (z, 1), t) ∈ G.lateCut.remainder.space := by
    apply (G.late_seam.symm.subset ?_).2
    exact ⟨(z, t), ⟨hz, ht⟩, rfl⟩
  apply AnnularCutConnectedness.isConnected_remainder_of_connected_bridge
    D.connected.isPreconnected (isPolyhedron_space G.cut.remainder).isClosed
    (isPolyhedron_space G.cut.neighborhood).isClosed
    ((union_comm _ _).trans G.cut.union_eq)
    (fun x hx => hseam.subset ⟨hx.2, hx.1⟩)
    (hconn (1 / 4) (by norm_num)) (hconn (3 / 4) (by norm_num)) hlate
    hLR hRR G.late_subset
  · exact ⟨P.map (P.parameter (z, 1), 1 / 4),
      ⟨(P.parameter (z, 1), 1 / 4),
        ⟨P.parameter_product.bijOn.mapsTo ⟨hz, by norm_num⟩, rfl⟩, rfl⟩,
      hpoint (1 / 4) (Or.inl rfl)⟩
  · exact ⟨P.map (P.parameter (z, 1), 3 / 4), hpoint (3 / 4) (Or.inr rfl),
      ⟨(P.parameter (z, 1), 3 / 4),
        ⟨P.parameter_product.bijOn.mapsTo ⟨hz, by norm_num⟩, rfl⟩, rfl⟩⟩

end Data
end RauzyN4.WalledAnnularCutTopology

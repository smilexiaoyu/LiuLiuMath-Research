import RauzyN4.ActualMeridianBoundaryFaces

/-!
An actual centered annulus product on the same neighborhood and with
the same four old boundary annuli.  Its middle annulus is constructed
as a slice of the actual marked circle-times-square model.  The
original annulus is not asserted to be this new pointwise slice.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualCenteredAnnulusProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

private theorem circle_polyhedron : IsPolyhedron Circle := by
  have hC : IsPLSphere 1 Circle := by
    change IsPLSphere 1 (stdSimplexBoundary 2)
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  exact hC.isPolyhedron

private theorem linear_interval :
    IsPLHomeomorphOn (fun u : ℝ => 2 * u - 1) I J := by
  simpa only [sub_eq_add_neg] using isPLHomeomorphOn_mul_add_Icc
    (m := 2) (c := -1) (a := 0) (b := 1) (a' := -1) (b' := 1)
    (by norm_num) (by norm_num) (by norm_num)

private theorem product_associator :
    IsPLHomeomorphOn (fun p : ((Fin 3 → ℝ) × ℝ) × ℝ => (p.1.1, (p.1.2, p.2)))
      ((Circle ×ˢ J) ×ˢ J) (Circle ×ˢ spliceSquare) := by
  let L := LinearEquiv.prodAssoc ℝ (Fin 3 → ℝ) ℝ ℝ
  have hp : IsPolyhedron ((Circle ×ˢ J) ×ˢ J) :=
    (circle_polyhedron.prod isHPolytope_Icc.isPolyhedron).prod isHPolytope_Icc.isPolyhedron
  have hpa : IsPiecewiseAffineOn L ((Circle ×ˢ J) ×ˢ J) :=
    (isPiecewiseAffineOn_of_affine L.toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
      hp (subset_univ _)
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp hpa
  refine ⟨fun p hp => ⟨hp.1.1, hp.1.2, hp.2⟩, ?_, ?_⟩
  · intro p _ q _ he
    exact L.injective he
  · rintro ⟨z, x, y⟩ ⟨hz, hx, hy⟩
    exact ⟨((z, x), y), ⟨⟨hz, hx⟩, hy⟩, rfl⟩

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C}

/-- The full product, its actual new central annulus, both complete
old horizontal traces, and both complete seam faces. -/
structure Data (S : RelativeAnnulusSeam.Coordinates C) where
  surface : Geometry.SimplicialComplex ℝ E
  finite_surface : surface.faces.Finite
  surface_manifold : IsCombinatorialManifoldWithBoundary 2 surface
  parameter : (Fin 3 → ℝ) × ℝ → E
  parameter_product : IsPLHomeomorphOn parameter Cylinder surface.space
  surface_boundary : (boundaryComplex 2 surface).space =
    parameter '' (Circle ×ˢ ({0, 1} : Set ℝ))
  squareModel : (Fin 3 → ℝ) × (ℝ × ℝ) → E
  square_product : IsPLHomeomorphOn squareModel (Circle ×ˢ spliceSquare) C.neighborhood.space
  parameter_eq : ∀ p ∈ Cylinder, parameter p = squareModel (p.1, (2 * p.2 - 1, 0))
  map : E × ℝ → E
  product : IsPLHomeomorphOn map (surface.space ×ˢ I) C.neighborhood.space
  product_parameter : ∀ z ∈ Circle, ∀ u ∈ I, ∀ v ∈ I,
    map (parameter (z, u), v) = squareModel (z, (2 * u - 1, 2 * v - 1))
  middle : ∀ x ∈ surface.space, map (x, 1 / 2) = x
  original_boundary : ∀ p ∈ surface.space ×ˢ I,
    map p ∈ (boundaryComplex 3 N).space ↔ p.1 ∈ (boundaryComplex 2 surface).space
  parameter_proper : ∀ p ∈ Cylinder,
    parameter p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1
  surface_region : surface.space ⊆ N.space ∩ U
  surface_disjoint_remainder : Disjoint surface.space C.remainder.space
  lower_image : map '' (surface.space ×ˢ {(0 : ℝ)}) =
    S.complementMap '' (Circle ×ˢ Icc 0 S.lowerLevel)
  upper_image : map '' (surface.space ×ˢ {(1 : ℝ)}) =
    S.complementMap '' (Circle ×ˢ Icc S.upperLevel 1)
  early_product : IsPLHomeomorphOn
    (fun p : (Fin 3 → ℝ) × ℝ => map (parameter (p.1, 0), p.2)) Cylinder S.trace0.space
  late_product : IsPLHomeomorphOn
    (fun p : (Fin 3 → ℝ) × ℝ => map (parameter (p.1, 1), p.2)) Cylinder S.trace1.space

variable {D : ActualAnnularMeridian.Data S} {B : ActualMeridianBicollar.Data D}
  {T : ActualMeridianMarkedCut.Data B}

private theorem model_original_boundary (Y : ActualMeridianClosedCylinder.Data T)
    {p : (Fin 3 → ℝ) × (ℝ × ℝ)} (hp : p ∈ Circle ×ˢ spliceSquare) :
    Y.model p ∈ (boundaryComplex 3 N).space ↔ p.2.1 = -1 ∨ p.2.1 = 1 := by
  have hleft : Y.model p ∈ S.trace0.space ↔ p.2.1 = -1 := by
    rw [← ActualMeridianBoundaryFaces.trace0_image Y]
    constructor
    · rintro ⟨q, hq, he⟩
      have hqS : q ∈ Circle ×ˢ spliceSquare :=
        ⟨hq.1, (show q.2.1 = -1 from hq.2.1).symm ▸ (by norm_num : (-1 : ℝ) ∈ J), hq.2.2⟩
      have hqp : q = p := Y.product.bijOn.injOn hqS hp he
      exact hqp ▸ (show q.2.1 = -1 from hq.2.1)
    · intro he
      exact ⟨p, ⟨hp.1, he, hp.2.2⟩, rfl⟩
  have hright : Y.model p ∈ S.trace1.space ↔ p.2.1 = 1 := by
    rw [← ActualMeridianBoundaryFaces.trace1_image Y]
    constructor
    · rintro ⟨q, hq, he⟩
      have hqS : q ∈ Circle ×ˢ spliceSquare :=
        ⟨hq.1, (show q.2.1 = 1 from hq.2.1).symm ▸ (by norm_num : (1 : ℝ) ∈ J), hq.2.2⟩
      have hqp : q = p := Y.product.bijOn.injOn hqS hp he
      exact hqp ▸ (show q.2.1 = 1 from hq.2.1)
    · intro he
      exact ⟨p, ⟨hp.1, he, hp.2.2⟩, rfl⟩
  constructor
  · intro hbd
    have ht : Y.model p ∈ C.boundaryTrace.space :=
      C.boundary_trace.subset ⟨Y.product.bijOn.mapsTo hp, hbd⟩
    rcases S.trace_union.subset ht with h0 | h1
    · exact Or.inl (hleft.mp h0)
    · exact Or.inr (hright.mp h1)
  · rintro (h0 | h1)
    · exact (S.trace0_boundary (hleft.mpr h0)).2
    · exact (S.trace1_boundary (hright.mpr h1)).2

/-- The same actual model internally supplies the finite central
annulus and its full product on the original neighborhood. -/
theorem exists_from_actual_model (Y : ActualMeridianClosedCylinder.Data T) :
    Nonempty (Data S) := by
  let κ : (Fin 3 → ℝ) × ℝ → E := fun p => Y.model (p.1, (2 * p.2 - 1, 0))
  let G : ((Fin 3 → ℝ) × ℝ) × ℝ → E :=
    fun p => Y.model (p.1.1, (2 * p.1.2 - 1, 2 * p.2 - 1))
  have hline : IsPLHomeomorphOn (fun u : ℝ => (2 * u - 1, (0 : ℝ)))
      I (J ×ˢ ({0} : Set ℝ)) :=
    linear_interval.trans (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const 0)
  have hsub : Circle ×ˢ (J ×ˢ ({0} : Set ℝ)) ⊆ Circle ×ˢ spliceSquare := by
    intro p hp
    exact ⟨hp.1, hp.2.1, (show p.2.2 = 0 from hp.2.2).symm ▸ (by norm_num : (0 : ℝ) ∈ J)⟩
  have hκ : IsPLHomeomorphOn κ Cylinder
      (Y.model '' (Circle ×ˢ (J ×ˢ ({0} : Set ℝ)))) :=
    (circle_polyhedron.isPLHomeomorphOn_id.prodMap hline).trans
      (Y.product.restrict
        (circle_polyhedron.prod (isHPolytope_Icc.isPolyhedron.prod
          (isHPolytope_singleton (0 : ℝ)).isPolyhedron)) hsub)
  have hG : IsPLHomeomorphOn G (Cylinder ×ˢ I) C.neighborhood.space :=
    (((circle_polyhedron.isPLHomeomorphOn_id.prodMap linear_interval).prodMap linear_interval).trans
      product_associator).trans Y.product
  have hApoly : IsPolyhedron (κ '' Cylinder) :=
    hκ.isPiecewiseAffineOn.isPolyhedron_image (circle_polyhedron.prod isHPolytope_Icc.isPolyhedron)
  obtain ⟨A, hAfin, hAspace⟩ := hApoly.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  have hκA : IsPLHomeomorphOn κ Cylinder A.space := by
    rw [hAspace, hκ.image_eq]
    exact hκ
  obtain ⟨hA, hAbd⟩ := PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus A hκA
  let κi := Function.invFunOn κ Cylinder
  let F : E × ℝ → E := fun p => G (κi p.1, p.2)
  have hF : IsPLHomeomorphOn F (A.space ×ˢ I) C.neighborhood.space :=
    (hκA.symm.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hG
  have hparameter (z : Fin 3 → ℝ) (hz : z ∈ Circle) (u : ℝ) (hu : u ∈ I)
      (v : ℝ) (hv : v ∈ I) :
      F (κ (z, u), v) = Y.model (z, (2 * u - 1, 2 * v - 1)) := by
    change G (κi (κ (z, u)), v) = _
    rw [show κi (κ (z, u)) = (z, u) from hκA.bijOn.invOn_invFunOn.1 ⟨hz, hu⟩]
  have hmiddle (x : E) (hx : x ∈ A.space) : F (x, 1 / 2) = x := by
    obtain ⟨⟨z, u⟩, ⟨hz, hu⟩, hκx⟩ := hκA.bijOn.surjOn hx
    rw [← hκx, hparameter z hz u hu (1 / 2) (by norm_num),
      show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
  have hκboundary {p : (Fin 3 → ℝ) × ℝ} (hp : p ∈ Cylinder) :
      κ p ∈ (boundaryComplex 2 A).space ↔ p.2 = 0 ∨ p.2 = 1 := by
    rw [hAbd]
    constructor
    · rintro ⟨q, hq, he⟩
      have hqI : q.2 ∈ I := by
        rcases hq.2 with h0 | h1
        · exact (show q.2 = 0 from h0).symm ▸ (by norm_num : (0 : ℝ) ∈ I)
        · exact (show q.2 = 1 from h1).symm ▸ (by norm_num : (1 : ℝ) ∈ I)
      have hqp : q = p := hκA.bijOn.injOn ⟨hq.1, hqI⟩ hp he
      exact hqp ▸ hq.2
    · intro h
      exact ⟨p, ⟨hp.1, h⟩, rfl⟩
  have hproper (p : E × ℝ) (hp : p ∈ A.space ×ˢ I) :
      F p ∈ (boundaryComplex 3 N).space ↔ p.1 ∈ (boundaryComplex 2 A).space := by
    let q := κi p.1
    have hq : q ∈ Cylinder := hκA.symm.bijOn.mapsTo hp.1
    have hqval : κ q = p.1 := hκA.bijOn.invOn_invFunOn.2 hp.1
    have hm : (q.1, (2 * q.2 - 1, 2 * p.2 - 1)) ∈ Circle ×ˢ spliceSquare :=
      ⟨hq.1, linear_interval.bijOn.mapsTo hq.2, linear_interval.bijOn.mapsTo hp.2⟩
    have hFbd : F p ∈ (boundaryComplex 3 N).space ↔ q.2 = 0 ∨ q.2 = 1 := by
      change Y.model (q.1, (2 * q.2 - 1, 2 * p.2 - 1)) ∈ _ ↔ _
      rw [model_original_boundary Y hm]
      constructor
      · rintro (h | h)
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · rintro (h | h)
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    have hAb : p.1 ∈ (boundaryComplex 2 A).space ↔ q.2 = 0 ∨ q.2 = 1 := by
      rw [← hqval]
      exact hκboundary hq
    exact hFbd.trans hAb.symm
  have hlevel (v : ℝ) (hv : v ∈ I) :
      F '' (A.space ×ˢ {v}) =
        Y.model '' (Circle ×ˢ (J ×ˢ ({2 * v - 1} : Set ℝ))) := by
    apply Subset.antisymm
    · rintro y ⟨⟨x, w⟩, ⟨hx, hw⟩, hxy⟩
      have hwv : w = v := hw
      obtain ⟨⟨z, u⟩, ⟨hz, hu⟩, hκx⟩ := hκA.bijOn.surjOn hx
      refine ⟨(z, (2 * u - 1, 2 * v - 1)),
        ⟨hz, linear_interval.bijOn.mapsTo hu, rfl⟩, ?_⟩
      have he : (x, w) = (κ (z, u), v) := Prod.ext hκx.symm hwv
      exact (hparameter z hz u hu v hv).symm.trans ((congrArg F he).symm.trans hxy)
    · rintro y ⟨⟨z, x, w⟩, ⟨hz, hx, hw⟩, hy⟩
      have hwv : w = 2 * v - 1 := hw
      obtain ⟨u, hu, hux⟩ := linear_interval.bijOn.surjOn hx
      refine ⟨(κ (z, u), v), ⟨hκA.bijOn.mapsTo ⟨hz, hu⟩, rfl⟩, ?_⟩
      have he : (z, (2 * u - 1, 2 * v - 1)) = (z, (x, w)) :=
        Prod.ext rfl (Prod.ext hux hwv.symm)
      exact (hparameter z hz u hu v hv).trans ((congrArg Y.model he).trans hy)
  have hcap0 : F '' (A.space ×ˢ {(0 : ℝ)}) =
      S.complementMap '' (Circle ×ˢ Icc 0 S.lowerLevel) := by
    rw [hlevel 0 (by norm_num), show (2 : ℝ) * 0 - 1 = -1 by norm_num]
    exact ActualMeridianBoundaryFaces.seam0_image Y
  have hcap1 : F '' (A.space ×ˢ {(1 : ℝ)}) =
      S.complementMap '' (Circle ×ˢ Icc S.upperLevel 1) := by
    rw [hlevel 1 (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact ActualMeridianBoundaryFaces.seam1_image Y
  have hearly : IsPLHomeomorphOn
      (fun p : (Fin 3 → ℝ) × ℝ => F (κ (p.1, 0), p.2)) Cylinder S.trace0.space := by
    apply (ActualMeridianBoundaryFaces.trace0_product Y).congr
    intro p hp
    change F (κ (p.1, 0), p.2) = Y.model (p.1, (-1, 2 * p.2 - 1))
    rw [hparameter p.1 hp.1 0 (by norm_num) p.2 hp.2,
      show (2 : ℝ) * 0 - 1 = -1 by norm_num]
  have hlate : IsPLHomeomorphOn
      (fun p : (Fin 3 → ℝ) × ℝ => F (κ (p.1, 1), p.2)) Cylinder S.trace1.space := by
    apply (ActualMeridianBoundaryFaces.trace1_product Y).congr
    intro p hp
    change F (κ (p.1, 1), p.2) = Y.model (p.1, (1, 2 * p.2 - 1))
    rw [hparameter p.1 hp.1 1 (by norm_num) p.2 hp.2,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num]
  have hregion : A.space ⊆ N.space ∩ U := by
    intro x hx
    apply C.neighborhood_region
    rw [← hmiddle x hx]
    exact hF.bijOn.mapsTo ⟨hx, by norm_num⟩
  have hdis : Disjoint A.space C.remainder.space := by
    apply Set.disjoint_left.mpr
    intro x hx hxR
    have hxW : x ∈ C.neighborhood.space := by
      rw [← hmiddle x hx]
      exact hF.bijOn.mapsTo ⟨hx, by norm_num⟩
    have hs := S.seam_eq.subset ⟨hxW, hxR⟩
    rcases hs with h0 | h1
    · obtain ⟨⟨y, v⟩, ⟨hy, hv⟩, hyx⟩ := hcap0.symm.subset h0
      have hv0 : v = 0 := hv
      have he := hF.bijOn.injOn
        (show (y, v) ∈ A.space ×ˢ I from ⟨hy, hv0.symm ▸ (by norm_num : (0 : ℝ) ∈ I)⟩)
        (show (x, (1 / 2 : ℝ)) ∈ A.space ×ˢ I from ⟨hx, by norm_num⟩)
        (hyx.trans (hmiddle x hx).symm)
      have ht : v = 1 / 2 := congrArg Prod.snd he
      linarith
    · obtain ⟨⟨y, v⟩, ⟨hy, hv⟩, hyx⟩ := hcap1.symm.subset h1
      have hv1 : v = 1 := hv
      have he := hF.bijOn.injOn
        (show (y, v) ∈ A.space ×ˢ I from ⟨hy, hv1.symm ▸ (by norm_num : (1 : ℝ) ∈ I)⟩)
        (show (x, (1 / 2 : ℝ)) ∈ A.space ×ˢ I from ⟨hx, by norm_num⟩)
        (hyx.trans (hmiddle x hx).symm)
      have ht : v = 1 / 2 := congrArg Prod.snd he
      linarith
  refine ⟨{
    surface := A
    finite_surface := hAfin
    surface_manifold := hA
    parameter := κ
    parameter_product := hκA
    surface_boundary := hAbd
    squareModel := Y.model
    square_product := Y.product
    parameter_eq := fun _ _ => rfl
    map := F
    product := hF
    product_parameter := hparameter
    middle := hmiddle
    original_boundary := hproper
    parameter_proper := ?_
    surface_region := hregion
    surface_disjoint_remainder := hdis
    lower_image := hcap0
    upper_image := hcap1
    early_product := hearly
    late_product := hlate }⟩
  intro p hp
  have hh := hproper (κ p, 1 / 2) ⟨hκA.bijOn.mapsTo hp, by norm_num⟩
  rw [hmiddle _ (hκA.bijOn.mapsTo hp)] at hh
  exact hh.trans (hκboundary hp)

/-- The original actual proper annulus and its actual cut produce
the complete marked centered product.  No neighborhood product,
meridian disk, wall bicollar or face coordinates are supplied by the
caller. -/
theorem exists_actual_centered_product
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    (hdim : Module.finrank ℝ E = 3)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) :
    ∃ S : RelativeAnnulusSeam.Coordinates C, Nonempty (Data S) := by
  obtain ⟨S, D, B, ⟨T⟩⟩ :=
    ActualMeridianMarkedCut.exists_actual_marked_ball_cut N hN hNor hdim C hf hproper
  obtain ⟨Y⟩ := ActualMeridianClosedCylinder.exists_actual_closed_cylinder T
  exact ⟨S, exists_from_actual_model Y⟩

end RauzyN4.ActualCenteredAnnulusProduct

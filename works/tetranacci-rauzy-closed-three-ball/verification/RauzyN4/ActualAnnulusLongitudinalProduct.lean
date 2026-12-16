import RauzyN4.ActualCenteredAnnulusProduct

/-!
The centered actual cut product also gives the product from its old
early annulus to its old late annulus.  Its entire new seam wall is
the same pointwise map as the centered product with the two interval
coordinates exchanged.  This is the local product used in regluing.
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

private def interchange (p : ((Fin 3 → ℝ) × ℝ) × ℝ) : ((Fin 3 → ℝ) × ℝ) × ℝ :=
  ((p.1.1, p.2), p.1.2)

private theorem interchange_product :
    IsPLHomeomorphOn interchange (Cylinder ×ˢ I) (Cylinder ×ˢ I) := by
  let outer : (((Fin 3 → ℝ) × ℝ) × ℝ) →ₗ[ℝ] ((Fin 3 → ℝ) × ℝ) :=
    LinearMap.fst ℝ ((Fin 3 → ℝ) × ℝ) ℝ
  let first : (((Fin 3 → ℝ) × ℝ) × ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    (LinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp outer
  let middle : (((Fin 3 → ℝ) × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp outer
  let last : (((Fin 3 → ℝ) × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.snd ℝ ((Fin 3 → ℝ) × ℝ) ℝ
  let L := (first.prod last).prod middle
  have hpoly : IsPolyhedron (Cylinder ×ˢ I) :=
    (circle_polyhedron.prod isHPolytope_Icc.isPolyhedron).prod isHPolytope_Icc.isPolyhedron
  have hpa : IsPiecewiseAffineOn interchange (Cylinder ×ˢ I) :=
    (isPiecewiseAffineOn_of_affine L.toAffineMap isOpen_univ).mono_of_isPolyhedron
      hpoly (subset_univ _)
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly hpa
  refine ⟨fun p hp => ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩, ?_, ?_⟩
  · intro p _ q _ he
    have hh := congrArg interchange he
    exact hh
  · intro p hp
    exact ⟨interchange p, ⟨⟨hp.1.1, hp.2⟩, hp.1.2⟩, rfl⟩

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C}

def earlyParameter (P : Data S) : (Fin 3 → ℝ) × ℝ → E :=
  fun p => P.map (P.parameter (p.1, 0), p.2)

def lateParameter (P : Data S) : (Fin 3 → ℝ) × ℝ → E :=
  fun p => P.map (P.parameter (p.1, 1), p.2)

def longitudinalMap (P : Data S) : E × ℝ → E := fun p =>
  let q := Function.invFunOn P.earlyParameter Cylinder p.1
  P.map (P.parameter (q.1, p.2), q.2)

/-- The two product directions are obtained by exchanging the two
actual interval parameters, without changing the neighborhood. -/
theorem longitudinal_product (P : Data S) :
    IsPLHomeomorphOn P.longitudinalMap (S.trace0.space ×ˢ I) C.neighborhood.space := by
  have hstd : IsPLHomeomorphOn
      (fun p : ((Fin 3 → ℝ) × ℝ) × ℝ => P.map (P.parameter p.1, p.2))
      (Cylinder ×ˢ I) C.neighborhood.space :=
    (P.parameter_product.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans P.product
  have hswapped : IsPLHomeomorphOn
      (fun p : ((Fin 3 → ℝ) × ℝ) × ℝ => P.map (P.parameter (p.1.1, p.2), p.1.2))
      (Cylinder ×ˢ I) C.neighborhood.space := interchange_product.trans hstd
  exact (P.early_product.symm.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans
    hswapped

/-- The whole wall parameter is retained pointwise, including both
seam components and all their endpoint circles. -/
theorem longitudinal_parameter (P : Data S) {z : Fin 3 → ℝ} (hz : z ∈ Circle)
    {w u : ℝ} (hw : w ∈ I) (hu : u ∈ I) :
    P.longitudinalMap (P.earlyParameter (z, w), u) = P.map (P.parameter (z, u), w) := by
  change P.map
    (P.parameter ((Function.invFunOn P.earlyParameter Cylinder (P.earlyParameter (z, w))).1, u),
      (Function.invFunOn P.earlyParameter Cylinder (P.earlyParameter (z, w))).2) = _
  have hinv : Function.invFunOn P.earlyParameter Cylinder (P.earlyParameter (z, w)) =
      (z, w) := P.early_product.bijOn.invOn_invFunOn.1 ⟨hz, hw⟩
  rw [hinv]

theorem longitudinal_lower (P : Data S) {x : E} (hx : x ∈ S.trace0.space) :
    P.longitudinalMap (x, 0) = x := by
  obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, hzx⟩ := P.early_product.bijOn.surjOn hx
  have h : P.longitudinalMap (P.earlyParameter (z, w), 0) = P.earlyParameter (z, w) :=
    P.longitudinal_parameter hz hw (by norm_num)
  exact (congrArg (fun y => P.longitudinalMap (y, 0)) hzx).symm.trans (h.trans hzx)

theorem longitudinal_upper_pointwise (P : Data S) {z : Fin 3 → ℝ} (hz : z ∈ Circle)
    {w : ℝ} (hw : w ∈ I) :
    P.longitudinalMap (P.earlyParameter (z, w), 1) = P.lateParameter (z, w) :=
  P.longitudinal_parameter hz hw (by norm_num)

theorem longitudinal_upper_image (P : Data S) :
    P.longitudinalMap '' (S.trace0.space ×ˢ {(1 : ℝ)}) = S.trace1.space := by
  apply Subset.antisymm
  · rintro y ⟨⟨x, u⟩, ⟨hx, hu⟩, hxy⟩
    have hu1 : u = 1 := hu
    obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, hzx⟩ := P.early_product.bijOn.surjOn hx
    have he : (x, u) = (P.earlyParameter (z, w), 1) := Prod.ext hzx.symm hu1
    have hh : P.lateParameter (z, w) = y :=
      (P.longitudinal_upper_pointwise hz hw).symm.trans
        ((congrArg P.longitudinalMap he).symm.trans hxy)
    exact hh ▸ P.late_product.bijOn.mapsTo ⟨hz, hw⟩
  · intro y hy
    obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, hzy⟩ := P.late_product.bijOn.surjOn hy
    exact ⟨(P.earlyParameter (z, w), 1), ⟨P.early_product.bijOn.mapsTo ⟨hz, hw⟩, rfl⟩,
      (P.longitudinal_upper_pointwise hz hw).trans hzy⟩

theorem early_boundary (P : Data S) :
    (boundaryComplex 2 S.trace0).space = P.earlyParameter '' (Circle ×ˢ ({0, 1} : Set ℝ)) := by
  letI : Finite S.trace0.faces := S.finite_trace0.to_subtype
  exact (PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus
    S.trace0 P.early_product).2

theorem late_boundary (P : Data S) :
    (boundaryComplex 2 S.trace1).space = P.lateParameter '' (Circle ×ˢ ({0, 1} : Set ℝ)) := by
  letI : Finite S.trace1.faces := S.finite_trace1.to_subtype
  exact (PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus
    S.trace1 P.late_product).2

/-- The complete wall of the early-to-late product is precisely the
actual intersection of the original neighborhood and its original
remainder. -/
theorem longitudinal_boundary_image (P : Data S) :
    P.longitudinalMap '' ((boundaryComplex 2 S.trace0).space ×ˢ I) =
      C.neighborhood.space ∩ C.remainder.space := by
  rw [S.seam_eq, ← P.lower_image, ← P.upper_image]
  apply Subset.antisymm
  · rintro y ⟨⟨x, u⟩, ⟨hx, hu⟩, hxy⟩
    obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, hzx⟩ := P.early_boundary.subset hx
    rcases hw with h0 | h1
    · have hw0 : w = 0 := h0
      have hh := P.longitudinal_parameter hz (by norm_num : (0 : ℝ) ∈ I) hu
      have he : P.earlyParameter (z, 0) = x := by simpa only [hw0] using hzx
      exact Or.inl ⟨(P.parameter (z, u), 0),
        ⟨P.parameter_product.bijOn.mapsTo ⟨hz, hu⟩, rfl⟩,
        hh.symm.trans ((congrArg (fun a => P.longitudinalMap (a, u)) he).trans hxy)⟩
    · have hw1 : w = 1 := h1
      have hh := P.longitudinal_parameter hz (by norm_num : (1 : ℝ) ∈ I) hu
      have he : P.earlyParameter (z, 1) = x := by simpa only [hw1] using hzx
      exact Or.inr ⟨(P.parameter (z, u), 1),
        ⟨P.parameter_product.bijOn.mapsTo ⟨hz, hu⟩, rfl⟩,
        hh.symm.trans ((congrArg (fun a => P.longitudinalMap (a, u)) he).trans hxy)⟩
  · intro y hy
    rcases hy with hy | hy
    · obtain ⟨⟨x, w⟩, ⟨hx, hw⟩, hxy⟩ := hy
      have hw0 : w = 0 := hw
      obtain ⟨⟨z, u⟩, ⟨hz, hu⟩, hzx⟩ := P.parameter_product.bijOn.surjOn hx
      refine ⟨(P.earlyParameter (z, 0), u),
        ⟨P.early_boundary.symm.subset ⟨(z, 0), ⟨hz, Or.inl rfl⟩, rfl⟩, hu⟩, ?_⟩
      exact (P.longitudinal_parameter hz (by norm_num : (0 : ℝ) ∈ I) hu).trans
        ((congrArg P.map (Prod.ext hzx hw0.symm)).trans hxy)
    · obtain ⟨⟨x, w⟩, ⟨hx, hw⟩, hxy⟩ := hy
      have hw1 : w = 1 := hw
      obtain ⟨⟨z, u⟩, ⟨hz, hu⟩, hzx⟩ := P.parameter_product.bijOn.surjOn hx
      refine ⟨(P.earlyParameter (z, 1), u),
        ⟨P.early_boundary.symm.subset ⟨(z, 1), ⟨hz, Or.inr rfl⟩, rfl⟩, hu⟩, ?_⟩
      exact (P.longitudinal_parameter hz (by norm_num : (1 : ℝ) ∈ I) hu).trans
        ((congrArg P.map (Prod.ext hzx hw1.symm)).trans hxy)

theorem longitudinal_wall_product (P : Data S) :
    IsPLHomeomorphOn P.longitudinalMap ((boundaryComplex 2 S.trace0).space ×ˢ I)
      (C.neighborhood.space ∩ C.remainder.space) := by
  letI : Finite S.trace0.faces := S.finite_trace0.to_subtype
  letI : Finite (boundaryComplex 2 S.trace0).faces :=
    (boundaryComplex_faces_finite 2 S.trace0).to_subtype
  have h := P.longitudinal_product.restrict
    ((isPolyhedron_space (boundaryComplex 2 S.trace0)).prod isHPolytope_Icc.isPolyhedron)
    (prod_mono (boundaryComplex_space_subset 2 S.trace0) subset_rfl)
  exact P.longitudinal_boundary_image ▸ h

/-- A concrete same-carrier local product for the global regluing
step, including every point of the new seam wall. -/
theorem actual_local_product_for_regluing (P : Data S) :
    IsPLHomeomorphOn P.longitudinalMap (S.trace0.space ×ˢ I) C.neighborhood.space ∧
    (∀ x ∈ S.trace0.space, P.longitudinalMap (x, 0) = x) ∧
    P.longitudinalMap '' (S.trace0.space ×ˢ {(1 : ℝ)}) = S.trace1.space ∧
    IsPLHomeomorphOn P.longitudinalMap ((boundaryComplex 2 S.trace0).space ×ˢ I)
      (C.neighborhood.space ∩ C.remainder.space) ∧
    ∀ z ∈ Circle, ∀ w ∈ I, ∀ u ∈ I,
      P.longitudinalMap (P.earlyParameter (z, w), u) = P.map (P.parameter (z, u), w) :=
  ⟨P.longitudinal_product, fun _ hx => P.longitudinal_lower hx,
    P.longitudinal_upper_image, P.longitudinal_wall_product,
    fun _ hz _ hw _ hu => P.longitudinal_parameter hz hw hu⟩

end RauzyN4.ActualCenteredAnnulusProduct.Data

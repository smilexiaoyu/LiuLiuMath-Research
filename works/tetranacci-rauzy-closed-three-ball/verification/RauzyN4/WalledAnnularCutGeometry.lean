import RauzyN4.WalledSurfaceCobordism
import RauzyN4.ActualAnnulusBandRegluing
import RauzyN4.ActualCurveProductCut
import RauzyN4.ActualSurfaceProductSeams
import RauzyN4.ActualProductRegluing

/-!
Actual horizontal faces and the complete prescribed wall after an
annular middle-band cut.  Both horizontal complementary surfaces are
constructed by the finite surface complement theorem.  The old wall
and the two new seam walls are glued as actual PL maps, preserving
their whole parameters.  Connectivity and fundamental-group descent
are deliberately separate conclusions of the global hierarchy.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.WalledAnnularCutGeometry

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

abbrev E3 := WalledSurfaceCobordism.E3
local instance : DecidableEq E3 := Classical.decEq _

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

def circleComplex : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) :=
  simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)

private theorem circle_space : circleComplex.space = Circle :=
  simplexBoundary_stdVertices_space 1

private theorem circle_finite : circleComplex.faces.Finite :=
  simplexBoundary_faces_finite _ _

private theorem circle_manifold : IsCombinatorialManifold 1 circleComplex := by
  letI : Finite
      (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  exact (isPLSphere_simplexBoundary_std 1).isCombinatorialManifold

private theorem circle_sphere : IsPLSphere 1 Circle := by
  rw [← circle_space]
  exact isPLSphere_simplexBoundary_std 1

variable {D : WalledSurfaceCobordism.Data} {U : Set E3}
  {f : (Fin 3 → ℝ) × ℝ → E3}
  {C : RelativeAnnulusCutCore.Data D.carrier (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C}

private theorem original_boundary_parameter
    (P : ActualCenteredAnnulusProduct.Data S)
    {z : Fin 3 → ℝ} (hz : z ∈ Circle) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I)
    (h : P.map (P.parameter (z, u), v) ∈ (boundaryComplex 3 D.carrier).space) :
    u = 0 ∨ u = 1 := by
  have hp : P.parameter (z, u) ∈ P.surface.space :=
    P.parameter_product.bijOn.mapsTo (show (z, u) ∈ Cylinder from ⟨hz, hu⟩)
  have ha := (P.original_boundary (P.parameter (z, u), v) ⟨hp, hv⟩).mp h
  have hm := (P.original_boundary (P.parameter (z, u), 1 / 2)
    ⟨hp, show (1 / 2 : ℝ) ∈ I by norm_num⟩).mpr ha
  rw [P.middle _ hp] at hm
  exact (P.parameter_proper (z, u) ⟨hz, hu⟩).mp hm

private theorem product_mem_early_iff
    (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space)
    {z : Fin 3 → ℝ} (hz : z ∈ Circle) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) :
    P.map (P.parameter (z, u), v) ∈ D.early.space ↔ u = 0 := by
  constructor
  · intro hx
    rcases original_boundary_parameter P hz hu hv (D.early_boundary hx) with he | he
    · exact he
    · have hl : P.map (P.parameter (z, u), v) ∈ D.late.space := by
        rw [he]
        exact h1 (P.late_product.bijOn.mapsTo (show (z, v) ∈ Cylinder from ⟨hz, hv⟩))
      exact False.elim (Set.disjoint_left.mp D.disjoint_faces hx hl)
  · intro he
    rw [he]
    exact h0 (P.early_product.bijOn.mapsTo (show (z, v) ∈ Cylinder from ⟨hz, hv⟩))

private theorem product_mem_late_iff
    (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space)
    {z : Fin 3 → ℝ} (hz : z ∈ Circle) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) :
    P.map (P.parameter (z, u), v) ∈ D.late.space ↔ u = 1 := by
  constructor
  · intro hx
    rcases original_boundary_parameter P hz hu hv (D.late_boundary hx) with he | he
    · have hl : P.map (P.parameter (z, u), v) ∈ D.early.space := by
        rw [he]
        exact h0 (P.early_product.bijOn.mapsTo (show (z, v) ∈ Cylinder from ⟨hz, hv⟩))
      exact False.elim (Set.disjoint_left.mp D.disjoint_faces hl hx)
    · exact he
  · intro he
    rw [he]
    exact h1 (P.late_product.bijOn.mapsTo (show (z, v) ∈ Cylinder from ⟨hz, hv⟩))

/-- Avoidance of the whole old wall is derived from properness and
the two actual horizontal traces; it is not an extra cut input. -/
theorem neighborhood_disjoint_old_wall
    (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space)
    (h0b : Disjoint S.trace0.space (boundaryComplex 2 D.early).space)
    (h1b : Disjoint S.trace1.space (boundaryComplex 2 D.late).space) :
    Disjoint C.neighborhood.space D.walls := by
  apply Set.disjoint_left.mpr
  intro x hxW hxWall
  obtain ⟨⟨a, v⟩, ⟨ha, hv⟩, hax⟩ := P.product.bijOn.surjOn hxW
  obtain ⟨⟨z, u⟩, ⟨hz, hu⟩, hza⟩ := P.parameter_product.bijOn.surjOn ha
  have he : P.map (P.parameter (z, u), v) = x :=
    (congrArg (fun y => P.map (y, v)) hza).trans hax
  have hbd : P.map (P.parameter (z, u), v) ∈ (boundaryComplex 3 D.carrier).space :=
    he.symm ▸ D.boundary_cover.subset (Or.inr hxWall)
  rcases original_boundary_parameter P hz hu hv hbd with hu0 | hu1
  · change u = 0 at hu0
    have hx0 : x ∈ S.trace0.space := by
      rw [← he, hu0]
      exact P.early_product.bijOn.mapsTo (show (z, v) ∈ Cylinder from ⟨hz, hv⟩)
    exact Set.disjoint_left.mp h0b hx0 (D.wall_early.subset ⟨hxWall, h0 hx0⟩)
  · change u = 1 at hu1
    have hx1 : x ∈ S.trace1.space := by
      rw [← he, hu1]
      exact P.late_product.bijOn.mapsTo (show (z, v) ∈ Cylinder from ⟨hz, hv⟩)
    exact Set.disjoint_left.mp h1b hx1 (D.wall_late.subset ⟨hxWall, h1 hx1⟩)

/-- The returned cut records are the very same records used by the
three-dimensional and horizontal open-cover constructions. -/
structure Data (P : ActualCenteredAnnulusProduct.Data S) (a b : ℝ) where
  cut : ActualSurfaceProductCut.Data D.carrier P.surface P.map a b
  earlyCut : ActualCurveProductCut.Data D.early circleComplex P.earlyParameter a b
  lateCut : ActualCurveProductCut.Data D.late circleComplex P.lateParameter a b
  early_orientable : letI : Finite earlyCut.remainder.faces := earlyCut.finite_remainder.to_subtype
    IsOrientable 2 earlyCut.remainder
  late_orientable : letI : Finite lateCut.remainder.faces := lateCut.finite_remainder.to_subtype
    IsOrientable 2 lateCut.remainder
  early_subset : earlyCut.remainder.space ⊆ cut.remainder.space
  late_subset : lateCut.remainder.space ⊆ cut.remainder.space
  disjoint_faces : Disjoint earlyCut.remainder.space lateCut.remainder.space
  early_trace : cut.neighborhood.space ∩ D.early.space = earlyCut.neighborhood.space
  late_trace : cut.neighborhood.space ∩ D.late.space = lateCut.neighborhood.space
  early_seam : cut.neighborhood.space ∩ earlyCut.remainder.space =
    P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ))
  late_seam : cut.neighborhood.space ∩ lateCut.remainder.space =
    P.lateParameter '' (Circle ×ˢ ({a, b} : Set ℝ))
  old_walls_retained : D.walls ⊆ cut.remainder.space
  cut_disjoint_old_walls : Disjoint cut.neighborhood.space D.walls
  wall : E3 × ℝ → E3
  wall_product : IsPLHomeomorphOn wall
    ((boundaryComplex 2 earlyCut.remainder).space ×ˢ I)
    (D.walls ∪ (cut.neighborhood.space ∩ cut.remainder.space))
  wall_zero : ∀ x ∈ (boundaryComplex 2 earlyCut.remainder).space, wall (x, 0) = x
  wall_one : wall '' ((boundaryComplex 2 earlyCut.remainder).space ×ˢ {(1 : ℝ)}) =
    (boundaryComplex 2 lateCut.remainder).space
  wall_early : (D.walls ∪ (cut.neighborhood.space ∩ cut.remainder.space)) ∩
    earlyCut.remainder.space = (boundaryComplex 2 earlyCut.remainder).space
  wall_late : (D.walls ∪ (cut.neighborhood.space ∩ cut.remainder.space)) ∩
    lateCut.remainder.space = (boundaryComplex 2 lateCut.remainder).space
  boundary_cover : (earlyCut.remainder.space ∪ lateCut.remainder.space) ∪
    (D.walls ∪ (cut.neighborhood.space ∩ cut.remainder.space)) =
      (boundaryComplex 3 cut.remainder).space
  old_wall_pointwise : EqOn wall D.wall
    ((boundaryComplex 2 D.early).space ×ˢ I)
  new_wall_pointwise : EqOn wall P.longitudinalMap
    ((P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ))) ×ˢ I)

/-- Both actual horizontal complements and the complete new wall
are produced internally.  No cut face, abstract wall, connectivity or
fundamental-group conclusion is taken as an additional input. -/
theorem exists_actual_geometry
    (D : WalledSurfaceCobordism.Data)
    {U : Set E3} {f : (Fin 3 → ℝ) × ℝ → E3}
    {C : RelativeAnnulusCutCore.Data D.carrier (f '' Cylinder) U}
    {S : RelativeAnnulusSeam.Coordinates C} (P : ActualCenteredAnnulusProduct.Data S)
    (h0 : S.trace0.space ⊆ D.early.space) (h1 : S.trace1.space ⊆ D.late.space)
    (h0b : Disjoint S.trace0.space (boundaryComplex 2 D.early).space)
    (h1b : Disjoint S.trace1.space (boundaryComplex 2 D.late).space)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    Nonempty (Data P a b) := by
  letI : Finite D.carrier.faces := D.finite_carrier.to_subtype
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite D.late.faces := D.finite_late.to_subtype
  letI : Finite P.surface.faces := P.finite_surface.to_subtype
  letI : Finite circleComplex.faces := circle_finite.to_subtype
  letI : Finite (boundaryComplex 2 D.early).faces := (boundaryComplex_faces_finite 2 D.early).to_subtype
  have hV : Icc a b ⊆ I := fun _ h => ⟨ha.trans h.1, h.2.trans hb⟩
  have hPair : ({a, b} : Set ℝ) ⊆ I := by
    rintro t (ht | ht)
    · have ht' : t = a := ht
      exact ht'.symm ▸ ⟨ha, hab.le.trans hb⟩
    · have ht' : t = b := ht
      exact ht'.symm ▸ ⟨ha.trans hab.le, hb⟩
  obtain ⟨T⟩ := ActualSurfaceProductCut.exists_actual_middle_cut
    D.carrier D.manifold P.surface P.surface_manifold P.product
    (fun _ hx => (C.neighborhood_region hx).1) P.original_boundary ha hb hab
  have heProd : IsPLHomeomorphOn P.earlyParameter (circleComplex.space ×ˢ I) S.trace0.space := by
    rw [circle_space]
    exact P.early_product
  have hlProd : IsPLHomeomorphOn P.lateParameter (circleComplex.space ×ˢ I) S.trace1.space := by
    rw [circle_space]
    exact P.late_product
  obtain ⟨A⟩ := ActualCurveProductCut.exists_actual_middle_cut
    D.early D.early_manifold circleComplex circle_manifold heProd h0 h0b ha hb hab
  obtain ⟨B⟩ := ActualCurveProductCut.exists_actual_middle_cut
    D.late D.late_manifold circleComplex circle_manifold hlProd h1 h1b ha hb hab
  letI : Finite T.neighborhood.faces := T.finite_neighborhood.to_subtype
  letI : Finite T.remainder.faces := T.finite_remainder.to_subtype
  letI : Finite A.neighborhood.faces := A.finite_neighborhood.to_subtype
  letI : Finite A.remainder.faces := A.finite_remainder.to_subtype
  letI : Finite B.neighborhood.faces := B.finite_neighborhood.to_subtype
  letI : Finite B.remainder.faces := B.finite_remainder.to_subtype
  letI : Finite (boundaryComplex 2 A.neighborhood).faces :=
    (boundaryComplex_faces_finite 2 A.neighborhood).to_subtype
  have hAs : A.neighborhood.space = P.earlyParameter '' (Circle ×ˢ Icc a b) := by
    simpa only [circle_space] using A.neighborhood_space
  have hBs : B.neighborhood.space = P.lateParameter '' (Circle ×ˢ Icc a b) := by
    simpa only [circle_space] using B.neighborhood_space
  have hAseam : A.neighborhood.space ∩ A.remainder.space =
      P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) := by
    simpa only [circle_space] using A.seam_eq
  have hBseam : B.neighborhood.space ∩ B.remainder.space =
      P.lateParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) := by
    simpa only [circle_space] using B.seam_eq
  have hAbd : (boundaryComplex 2 A.remainder).space =
      (boundaryComplex 2 D.early).space ∪ P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) := by
    simpa only [circle_space] using A.remainder_boundary
  have hBbd : (boundaryComplex 2 B.remainder).space =
      (boundaryComplex 2 D.late).space ∪ P.lateParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) := by
    simpa only [circle_space] using B.remainder_boundary
  have hTA : T.neighborhood.space ∩ D.early.space = A.neighborhood.space := by
    apply Subset.antisymm
    · rintro x ⟨hxT, hxA⟩
      obtain ⟨⟨p, v⟩, ⟨hp, hv⟩, hpx⟩ := T.neighborhood_space.subset hxT
      obtain ⟨⟨z, u⟩, ⟨hz, hu⟩, hzp⟩ := P.parameter_product.bijOn.surjOn hp
      have he : P.map (P.parameter (z, u), v) = x :=
        (congrArg (fun y => P.map (y, v)) hzp).trans hpx
      have hu0 := (product_mem_early_iff P h0 h1 hz hu (hV hv)).mp (he.symm ▸ hxA)
      change u = 0 at hu0
      apply hAs.symm.subset
      refine ⟨(z, v), ⟨hz, hv⟩, ?_⟩
      change P.map (P.parameter (z, 0), v) = x
      rwa [hu0] at he
    · intro x hx
      obtain ⟨⟨z, v⟩, ⟨hz, hv⟩, hzx⟩ := hAs.subset hx
      refine ⟨T.neighborhood_space.symm.subset ?_, A.neighborhood_subset hx⟩
      exact ⟨(P.parameter (z, 0), v),
        ⟨P.parameter_product.bijOn.mapsTo ⟨hz, by norm_num⟩, hv⟩, hzx⟩
  have hTB : T.neighborhood.space ∩ D.late.space = B.neighborhood.space := by
    apply Subset.antisymm
    · rintro x ⟨hxT, hxB⟩
      obtain ⟨⟨p, v⟩, ⟨hp, hv⟩, hpx⟩ := T.neighborhood_space.subset hxT
      obtain ⟨⟨z, u⟩, ⟨hz, hu⟩, hzp⟩ := P.parameter_product.bijOn.surjOn hp
      have he : P.map (P.parameter (z, u), v) = x :=
        (congrArg (fun y => P.map (y, v)) hzp).trans hpx
      have hu1 := (product_mem_late_iff P h0 h1 hz hu (hV hv)).mp (he.symm ▸ hxB)
      change u = 1 at hu1
      apply hBs.symm.subset
      refine ⟨(z, v), ⟨hz, hv⟩, ?_⟩
      change P.map (P.parameter (z, 1), v) = x
      rwa [hu1] at he
    · intro x hx
      obtain ⟨⟨z, v⟩, ⟨hz, hv⟩, hzx⟩ := hBs.subset hx
      refine ⟨T.neighborhood_space.symm.subset ?_, B.neighborhood_subset hx⟩
      exact ⟨(P.parameter (z, 1), v),
        ⟨P.parameter_product.bijOn.mapsTo ⟨hz, by norm_num⟩, hv⟩, hzx⟩
  have hAr : A.remainder.space ⊆ T.remainder.space := by
    rw [A.remainder_space, T.remainder_space]
    apply closure_mono
    rintro x ⟨hx, hxA⟩
    exact ⟨D.early_subset hx, fun hxT => hxA (hTA.subset ⟨hxT, hx⟩)⟩
  have hBr : B.remainder.space ⊆ T.remainder.space := by
    rw [B.remainder_space, T.remainder_space]
    apply closure_mono
    rintro x ⟨hx, hxB⟩
    exact ⟨D.late_subset hx, fun hxT => hxB (hTB.subset ⟨hxT, hx⟩)⟩
  have hTAr : T.neighborhood.space ∩ A.remainder.space =
      P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) := by
    apply Subset.antisymm
    · rintro x ⟨hxT, hxA⟩
      exact hAseam.subset ⟨hTA.subset ⟨hxT, A.remainder_subset hxA⟩, hxA⟩
    · intro x hx
      have hxA := hAseam.symm.subset hx
      exact ⟨(hTA.symm.subset hxA.1).1, hxA.2⟩
  have hTBr : T.neighborhood.space ∩ B.remainder.space =
      P.lateParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) := by
    apply Subset.antisymm
    · rintro x ⟨hxT, hxB⟩
      exact hBseam.subset ⟨hTB.subset ⟨hxT, B.remainder_subset hxB⟩, hxB⟩
    · intro x hx
      have hxB := hBseam.symm.subset hx
      exact ⟨(hTB.symm.subset hxB.1).1, hxB.2⟩
  have hTW : T.neighborhood.space ⊆ C.neighborhood.space := by
    rw [T.neighborhood_space]
    rintro x ⟨p, hp, rfl⟩
    exact P.product.bijOn.mapsTo ⟨hp.1, hV hp.2⟩
  have hdis := (neighborhood_disjoint_old_wall P h0 h1 h0b h1b).mono_left hTW
  have hWallR : D.walls ⊆ T.remainder.space := by
    intro x hx
    rw [T.remainder_space]
    exact subset_closure ⟨D.wall_subset hx, fun hxT => Set.disjoint_left.mp hdis hxT hx⟩
  have hWallClosed : IsClosed D.walls := by
    rw [← D.wall_product.image_eq]
    have hc : IsCompact ((boundaryComplex 2 D.early).space ×ˢ I) :=
      (isPolyhedron_space (boundaryComplex 2 D.early)).isCompact.prod isCompact_Icc
    exact (hc.image_of_continuousOn D.wall_product.isPiecewiseAffineOn.continuousOn).isClosed
  have hdiff : (boundaryComplex 3 D.carrier).space \ T.neighborhood.space =
      (D.early.space \ A.neighborhood.space) ∪
        (D.late.space \ B.neighborhood.space) ∪ D.walls := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxT⟩
      rcases D.boundary_cover.symm.subset hx with (hxA | hxB) | hxW
      · exact Or.inl (Or.inl ⟨hxA, fun h => hxT (hTA.symm.subset h).1⟩)
      · exact Or.inl (Or.inr ⟨hxB, fun h => hxT (hTB.symm.subset h).1⟩)
      · exact Or.inr hxW
    · rintro x ((hxA | hxB) | hxW)
      · exact ⟨D.early_boundary hxA.1, fun hxT => hxA.2 (hTA.subset ⟨hxT, hxA.1⟩)⟩
      · exact ⟨D.late_boundary hxB.1, fun hxT => hxB.2 (hTB.subset ⟨hxT, hxB.1⟩)⟩
      · exact ⟨D.boundary_cover.subset (Or.inr hxW), fun hxT => Set.disjoint_left.mp hdis hxT hxW⟩
  have hOldClosure : closure ((boundaryComplex 3 D.carrier).space \ T.neighborhood.space) =
      (A.remainder.space ∪ B.remainder.space) ∪ D.walls := by
    rw [hdiff, closure_union, closure_union, ← A.remainder_space, ← B.remainder_space,
      hWallClosed.closure_eq]
  let J0 := P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ))
  let J1 := P.lateParameter '' (Circle ×ˢ ({a, b} : Set ℝ))
  let Z := T.neighborhood.space ∩ T.remainder.space
  have hZ : Z = P.map '' (P.surface.space ×ˢ ({a, b} : Set ℝ)) :=
    ActualSurfaceProductSeams.actual_seam_eq_end_faces P.surface_manifold T
      P.product P.original_boundary ha hb hab.le
  have hJ0poly : IsPolyhedron J0 := by
    have hbd : (boundaryComplex 2 A.neighborhood).space = J0 := by
      simpa only [circle_space] using A.neighborhood_boundary
    rw [← hbd]
    exact isPolyhedron_space (boundaryComplex 2 A.neighborhood)
  have hJ0trace : J0 ⊆ S.trace0.space := by
    rintro x ⟨p, hp, rfl⟩
    exact P.early_product.bijOn.mapsTo ⟨hp.1, hPair hp.2⟩
  have hnew : IsPLHomeomorphOn P.longitudinalMap (J0 ×ˢ I) Z := by
    have h := P.longitudinal_product.restrict
      (hJ0poly.prod isHPolytope_Icc.isPolyhedron) (prod_mono hJ0trace subset_rfl)
    have he : P.longitudinalMap '' (J0 ×ˢ I) = Z :=
      (P.longitudinal_subcylinder_image hPair).trans hZ.symm
    exact he ▸ h
  have hsrcdis : Disjoint ((boundaryComplex 2 D.early).space ×ˢ I) (J0 ×ˢ I) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp h0b (hJ0trace hq.1) hp.1
  have htgtdis : Disjoint D.walls Z := hdis.symm.mono_right inter_subset_left
  obtain ⟨w, hw, hwOld, hwNew⟩ := exists_isPLHomeomorphOn_union
    ((isPolyhedron_space (boundaryComplex 2 D.early)).prod isHPolytope_Icc.isPolyhedron)
    (hJ0poly.prod isHPolytope_Icc.isPolyhedron) D.wall_product hnew
    (by
      intro p hp
      exact False.elim (Set.disjoint_left.mp hsrcdis hp.1 hp.2))
    (by
      intro x hx
      exact False.elim (Set.disjoint_left.mp htgtdis hx.1 hx.2))
  have hw' : IsPLHomeomorphOn w ((boundaryComplex 2 A.remainder).space ×ˢ I) (D.walls ∪ Z) := by
    rw [hAbd, union_prod]
    exact hw
  have hw0 : ∀ x ∈ (boundaryComplex 2 A.remainder).space, w (x, 0) = x := by
    intro x hx
    rcases hAbd.subset hx with hxOld | hxNew
    · exact (hwOld ⟨hxOld, le_rfl, zero_le_one⟩).trans (D.wall_zero x hxOld)
    · exact (hwNew ⟨hxNew, le_rfl, zero_le_one⟩).trans (P.longitudinal_lower (hJ0trace hxNew))
  have hw1 : w '' ((boundaryComplex 2 A.remainder).space ×ˢ {(1 : ℝ)}) =
      (boundaryComplex 2 B.remainder).space := by
    have hsub0 : (boundaryComplex 2 D.early).space ×ˢ {(1 : ℝ)} ⊆
        (boundaryComplex 2 D.early).space ×ˢ I := by
      intro p hp
      exact ⟨hp.1, (show p.2 = 1 from hp.2).symm ▸ ⟨zero_le_one, le_rfl⟩⟩
    have hsub1 : J0 ×ˢ {(1 : ℝ)} ⊆ J0 ×ˢ I := by
      intro p hp
      exact ⟨hp.1, (show p.2 = 1 from hp.2).symm ▸ ⟨zero_le_one, le_rfl⟩⟩
    rw [hAbd, union_prod, image_union, (hwOld.mono hsub0).image_eq,
      (hwNew.mono hsub1).image_eq, D.wall_one]
    exact congrArg (fun Y => (boundaryComplex 2 D.late).space ∪ Y)
      (P.longitudinal_subcylinder_upper_image hPair) |>.trans hBbd.symm
  have hOldA : D.walls ∩ A.remainder.space = (boundaryComplex 2 D.early).space := by
    apply Subset.antisymm
    · rintro x ⟨hxW, hxA⟩
      exact D.wall_early.subset ⟨hxW, A.remainder_subset hxA⟩
    · intro x hx
      exact ⟨(D.wall_early.symm.subset hx).1, A.old_boundary_retained hx⟩
  have hOldB : D.walls ∩ B.remainder.space = (boundaryComplex 2 D.late).space := by
    apply Subset.antisymm
    · rintro x ⟨hxW, hxB⟩
      exact D.wall_late.subset ⟨hxW, B.remainder_subset hxB⟩
    · intro x hx
      exact ⟨(D.wall_late.symm.subset hx).1, B.old_boundary_retained hx⟩
  have hZA : Z ∩ A.remainder.space = J0 := by
    apply Subset.antisymm
    · rintro x ⟨hxZ, hxA⟩
      exact hTAr.subset ⟨hxZ.1, hxA⟩
    · intro x hx
      have hxA := hTAr.symm.subset hx
      exact ⟨⟨hxA.1, hAr hxA.2⟩, hxA.2⟩
  have hZB : Z ∩ B.remainder.space = J1 := by
    apply Subset.antisymm
    · rintro x ⟨hxZ, hxB⟩
      exact hTBr.subset ⟨hxZ.1, hxB⟩
    · intro x hx
      have hxB := hTBr.symm.subset hx
      exact ⟨⟨hxB.1, hBr hxB.2⟩, hxB.2⟩
  have hwA : (D.walls ∪ Z) ∩ A.remainder.space = (boundaryComplex 2 A.remainder).space := by
    rw [union_inter_distrib_right, hOldA, hZA]
    exact hAbd.symm
  have hwB : (D.walls ∪ Z) ∩ B.remainder.space = (boundaryComplex 2 B.remainder).space := by
    rw [union_inter_distrib_right, hOldB, hZB]
    exact hBbd.symm
  have hcover : (A.remainder.space ∪ B.remainder.space) ∪ (D.walls ∪ Z) =
      (boundaryComplex 3 T.remainder).space := by
    rw [T.remainder_boundary, hOldClosure, ← T.seam_eq]
    exact (union_assoc _ _ _).symm
  exact ⟨{
    cut := T
    earlyCut := A
    lateCut := B
    early_orientable := D.early_orientable.of_space_subset
      D.early A.remainder A.remainder_subset D.early_manifold A.remainder_manifold
    late_orientable := D.late_orientable.of_space_subset
      D.late B.remainder B.remainder_subset D.late_manifold B.remainder_manifold
    early_subset := hAr
    late_subset := hBr
    disjoint_faces := D.disjoint_faces.mono A.remainder_subset B.remainder_subset
    early_trace := hTA
    late_trace := hTB
    early_seam := hTAr
    late_seam := hTBr
    old_walls_retained := hWallR
    cut_disjoint_old_walls := hdis
    wall := w
    wall_product := hw'
    wall_zero := hw0
    wall_one := hw1
    wall_early := hwA
    wall_late := hwB
    boundary_cover := hcover
    old_wall_pointwise := hwOld
    new_wall_pointwise := hwNew
  }⟩

namespace Data

variable {P : ActualCenteredAnnulusProduct.Data S} {a b : ℝ}

/-- Removing the actual annular band preserves the horizontal Euler
characteristic, including when old boundary components are present. -/
theorem early_euler (G : Data P a b) (hab : a < b) :
    letI : Finite D.early.faces := D.finite_early.to_subtype
    letI : Finite G.earlyCut.remainder.faces := G.earlyCut.finite_remainder.to_subtype
    eulerChar G.earlyCut.remainder = eulerChar D.early := by
  letI : Finite D.early.faces := D.finite_early.to_subtype
  letI : Finite G.earlyCut.neighborhood.faces := G.earlyCut.finite_neighborhood.to_subtype
  letI : Finite G.earlyCut.remainder.faces := G.earlyCut.finite_remainder.to_subtype
  have hp : IsPLHomeomorphOn P.earlyParameter (Circle ×ˢ Icc a b) G.earlyCut.neighborhood.space := by
    simpa only [circle_space] using G.earlyCut.product_map
  have hm : G.earlyCut.neighborhood.space ∩ G.earlyCut.remainder.space =
      P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) := by
    simpa only [circle_space] using G.earlyCut.seam_eq
  exact eulerChar_eq_of_annulus_complement D.early G.earlyCut.neighborhood
    G.earlyCut.remainder circle_sphere hab hp G.earlyCut.union_eq hm

theorem late_euler (G : Data P a b) (hab : a < b) :
    letI : Finite D.late.faces := D.finite_late.to_subtype
    letI : Finite G.lateCut.remainder.faces := G.lateCut.finite_remainder.to_subtype
    eulerChar G.lateCut.remainder = eulerChar D.late := by
  letI : Finite D.late.faces := D.finite_late.to_subtype
  letI : Finite G.lateCut.neighborhood.faces := G.lateCut.finite_neighborhood.to_subtype
  letI : Finite G.lateCut.remainder.faces := G.lateCut.finite_remainder.to_subtype
  have hp : IsPLHomeomorphOn P.lateParameter (Circle ×ˢ Icc a b) G.lateCut.neighborhood.space := by
    simpa only [circle_space] using G.lateCut.product_map
  have hm : G.lateCut.neighborhood.space ∩ G.lateCut.remainder.space =
      P.lateParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) := by
    simpa only [circle_space] using G.lateCut.seam_eq
  exact eulerChar_eq_of_annulus_complement D.late G.lateCut.neighborhood
    G.lateCut.remainder circle_sphere hab hp G.lateCut.union_eq hm

/-- A product on the smaller actual remainder, with its entire
prescribed wall, reconstructs the original marked product.  The
second piece is the product already constructed inside the same
middle band, and the whole overlap parameters agree pointwise. -/
theorem reglue_marked_product (G : Data P a b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    {q : E3 × ℝ → E3}
    (hq : IsPLHomeomorphOn q (G.earlyCut.remainder.space ×ˢ I) G.cut.remainder.space)
    (hq0 : ∀ x ∈ G.earlyCut.remainder.space, q (x, 0) = x)
    (hq1 : q '' (G.earlyCut.remainder.space ×ˢ {(1 : ℝ)}) = G.lateCut.remainder.space)
    (hqw : EqOn q G.wall ((boundaryComplex 2 G.earlyCut.remainder).space ×ˢ I)) :
    D.HasMarkedProduct := by
  letI : Finite G.earlyCut.neighborhood.faces := G.earlyCut.finite_neighborhood.to_subtype
  letI : Finite G.earlyCut.remainder.faces := G.earlyCut.finite_remainder.to_subtype
  letI : Finite P.surface.faces := P.finite_surface.to_subtype
  have hV : Icc a b ⊆ I := fun _ h => ⟨ha.trans h.1, h.2.trans hb⟩
  have hPair : ({a, b} : Set ℝ) ⊆ I := by
    rintro t (ht | ht)
    · exact (show t = a from ht).symm ▸ ⟨ha, hab.le.trans hb⟩
    · exact (show t = b from ht).symm ▸ ⟨ha.trans hab.le, hb⟩
  have hsp : G.earlyCut.neighborhood.space = P.earlyParameter '' (Circle ×ˢ Icc a b) := by
    simpa only [circle_space] using G.earlyCut.neighborhood_space
  have hlsp : G.lateCut.neighborhood.space = P.lateParameter '' (Circle ×ˢ Icc a b) := by
    simpa only [circle_space] using G.lateCut.neighborhood_space
  have htrace : G.earlyCut.neighborhood.space ⊆ S.trace0.space := by
    rw [hsp]
    rintro x ⟨p, hp, rfl⟩
    exact P.early_product.bijOn.mapsTo ⟨hp.1, hV hp.2⟩
  have hg : IsPLHomeomorphOn P.longitudinalMap (G.earlyCut.neighborhood.space ×ˢ I)
      G.cut.neighborhood.space := by
    rw [hsp, G.cut.neighborhood_space]
    exact P.longitudinal_middle_product ha hab hb
  have hg1 : P.longitudinalMap '' (G.earlyCut.neighborhood.space ×ˢ {(1 : ℝ)}) =
      G.lateCut.neighborhood.space := by
    rw [hsp, hlsp]
    exact P.longitudinal_subcylinder_upper_image hV
  have hmeetSrc : G.earlyCut.remainder.space ∩ G.earlyCut.neighborhood.space =
      P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) := by
    rw [inter_comm]
    simpa only [circle_space] using G.earlyCut.seam_eq
  have hbd : (boundaryComplex 2 G.earlyCut.remainder).space =
      (boundaryComplex 2 D.early).space ∪ P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ)) := by
    simpa only [circle_space] using G.earlyCut.remainder_boundary
  have hagree : EqOn q P.longitudinalMap
      ((G.earlyCut.remainder.space ∩ G.earlyCut.neighborhood.space) ×ˢ I) := by
    intro p hp
    have hx := hmeetSrc.subset hp.1
    exact (hqw ⟨hbd.symm.subset (Or.inr hx), hp.2⟩).trans
      (G.new_wall_pointwise ⟨hx, hp.2⟩)
  have hNewImage : P.longitudinalMap ''
      ((P.earlyParameter '' (Circle ×ˢ ({a, b} : Set ℝ))) ×ˢ I) =
        G.cut.neighborhood.space ∩ G.cut.remainder.space := by
    rw [P.longitudinal_subcylinder_image hPair]
    exact (ActualSurfaceProductSeams.actual_seam_eq_end_faces P.surface_manifold G.cut
      P.product P.original_boundary ha hb hab.le).symm
  have hmeet : G.cut.remainder.space ∩ G.cut.neighborhood.space =
      q '' ((G.earlyCut.remainder.space ∩ G.earlyCut.neighborhood.space) ×ˢ I) := by
    rw [hagree.image_eq, hmeetSrc, hNewImage, inter_comm]
  have hqwOld : EqOn q D.wall
      ((G.earlyCut.remainder.space ∩ (boundaryComplex 2 D.early).space) ×ˢ I) := by
    intro p hp
    exact (hqw ⟨hbd.symm.subset (Or.inl hp.1.2), hp.2⟩).trans
      (G.old_wall_pointwise ⟨hp.1.2, hp.2⟩)
  have hgwOld : EqOn P.longitudinalMap D.wall
      ((G.earlyCut.neighborhood.space ∩ (boundaryComplex 2 D.early).space) ×ˢ I) := by
    intro p hp
    have hT := (G.early_trace.symm.subset hp.1.1).1
    have hW := (D.wall_early.symm.subset hp.1.2).1
    exact False.elim (Set.disjoint_left.mp G.cut_disjoint_old_walls hT hW)
  obtain ⟨H, hH, _, _, hH0, hH1, hHw⟩ := ActualProductRegluing.exists_actual_reglued_product
    (isPolyhedron_space G.earlyCut.remainder) (isPolyhedron_space G.earlyCut.neighborhood)
    ((union_comm _ _).trans G.earlyCut.union_eq)
    ((union_comm _ _).trans G.cut.union_eq)
    ((union_comm _ _).trans G.lateCut.union_eq)
    hq hg hagree hmeet hq0 (fun _ hx => P.longitudinal_lower (htrace hx)) hq1 hg1
    (boundaryComplex_space_subset 2 D.early) hqwOld hgwOld
  exact ⟨H, hH, hH0, hH1, hHw⟩

end Data

end RauzyN4.WalledAnnularCutGeometry

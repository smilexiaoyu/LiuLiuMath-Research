import RauzyN4.ActualMeridianRectangle
import RauzyN4.ProperDiskCut

/-!
Reparameterize the entire actual centered cutting prism by the
marked meridian square.  The actual two cap disks and the actual
side wall are retained.  On either cap boundary the map is exactly
the original wall collar applied to the marked square boundary.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualAnnularMeridian

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

variable {N : Geometry.SimplicialComplex ℝ E} {U V : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {D : Data S}

def RectangleData.prismMap (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter) : (ℝ × ℝ) × ℝ → E :=
  fun p => T.prismMap (Q.diskCoordinates p.1, p.2)

def RectangleData.cap0Map (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter) : ℝ × ℝ → E :=
  T.cap0Map ∘ Q.diskCoordinates

def RectangleData.cap1Map (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter) : ℝ × ℝ → E :=
  T.cap1Map ∘ Q.diskCoordinates

theorem RectangleData.prism_product (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter) :
    IsPLHomeomorphOn (Q.prismMap T) (spliceSquare ×ˢ Icc (-1 : ℝ) 1) T.neighborhood.space :=
  (Q.diskCoordinates_product.prodMap
    (isPLHomeomorphOn_id_of_isHPolytope isHPolytope_Icc)).trans T.prism_product

theorem RectangleData.prism_middle (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter)
    {x : ℝ × ℝ} (hx : x ∈ spliceSquare) : Q.prismMap T (x, 0) = Q.map x := by
  change T.prismMap (Q.diskCoordinates x, 0) = Q.map x
  rw [T.prism_middle _ (Q.diskCoordinates_product.bijOn.mapsTo hx)]
  exact Q.diskCoordinates_parameter hx

theorem RectangleData.cap0_product (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter) :
    IsPLHomeomorphOn (Q.cap0Map T) spliceSquare T.cap0 :=
  Q.diskCoordinates_product.trans T.cap0_product

theorem RectangleData.cap1_product (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter) :
    IsPLHomeomorphOn (Q.cap1Map T) spliceSquare T.cap1 :=
  Q.diskCoordinates_product.trans T.cap1_product

theorem RectangleData.prism_cap0 (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter)
    {x : ℝ × ℝ} (hx : x ∈ spliceSquare) : Q.prismMap T (x, -1) = Q.cap0Map T x :=
  (T.cap0_parameter _ (Q.diskCoordinates_product.bijOn.mapsTo hx)).symm

theorem RectangleData.prism_cap1 (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter)
    {x : ℝ × ℝ} (hx : x ∈ spliceSquare) : Q.prismMap T (x, 1) = Q.cap1Map T x :=
  (T.cap1_parameter _ (Q.diskCoordinates_product.bijOn.mapsTo hx)).symm

theorem RectangleData.prism_wall (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter) :
    Q.prismMap T '' (spliceSquareBoundary ×ˢ Icc (-1 : ℝ) 1) = T.wall := by
  rw [T.wall_eq]
  apply Subset.antisymm
  · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact ⟨(Q.diskCoordinates x, t),
      ⟨Q.diskCoordinates_boundary.subset ⟨x, hx, rfl⟩, ht⟩, rfl⟩
  · rintro y ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    obtain ⟨x, hx, hxu⟩ := Q.diskCoordinates_boundary.symm.subset hu
    refine ⟨(x, t), ⟨hx, ht⟩, ?_⟩
    change T.prismMap (Q.diskCoordinates x, t) = T.prismMap (u, t)
    rw [hxu]

theorem RectangleData.prism_cap0_image (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter) :
    Q.prismMap T '' (spliceSquare ×ˢ {(-1 : ℝ)}) = T.cap0 := by
  apply Subset.antisymm
  · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht' : t = -1 := ht
    subst t
    rw [Q.prism_cap0 T hx]
    exact (Q.cap0_product T).bijOn.mapsTo hx
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := (Q.cap0_product T).bijOn.surjOn hy
    exact ⟨(x, -1), ⟨hx, rfl⟩, (Q.prism_cap0 T hx).trans hxy⟩

theorem RectangleData.prism_cap1_image (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter) :
    Q.prismMap T '' (spliceSquare ×ˢ {(1 : ℝ)}) = T.cap1 := by
  apply Subset.antisymm
  · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht' : t = 1 := ht
    subst t
    rw [Q.prism_cap1 T hx]
    exact (Q.cap1_product T).bijOn.mapsTo hx
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := (Q.cap1_product T).bijOn.surjOn hy
    exact ⟨(x, 1), ⟨hx, rfl⟩, (Q.prism_cap1 T hx).trans hxy⟩

theorem RectangleData.cap0_boundary (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter) :
    Q.cap0Map T '' spliceSquareBoundary = T.cap0Map '' stdSimplexBoundary 2 := by
  change (T.cap0Map ∘ Q.diskCoordinates) '' spliceSquareBoundary = _
  rw [image_comp, Q.diskCoordinates_boundary]

theorem RectangleData.cap1_boundary (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter) :
    Q.cap1Map T '' spliceSquareBoundary = T.cap1Map '' stdSimplexBoundary 2 := by
  change (T.cap1Map ∘ Q.diskCoordinates) '' spliceSquareBoundary = _
  rw [image_comp, Q.diskCoordinates_boundary]

/-- On the lower cap, every marked boundary point is transported by
the original wall collar with the original collar parameter. -/
theorem RectangleData.cap0_boundary_pointwise (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter)
    {x : ℝ × ℝ} (hx : x ∈ spliceSquareBoundary) :
    Q.cap0Map T x = T.wallMap (Q.map x, -1) := by
  have hξ : Q.diskCoordinates x ∈ stdSimplexBoundary 2 :=
    Q.diskCoordinates_boundary.subset ⟨x, hx, rfl⟩
  have h := (T.cap0_parameter _ hξ.1).trans
    (T.wall_parameter _ hξ (-1) (by norm_num)).symm
  rw [Q.diskCoordinates_parameter hx.1] at h
  exact h

/-- The same pointwise marking holds on the upper cap. -/
theorem RectangleData.cap1_boundary_pointwise (Q : RectangleData D)
    (T : ProperDiskCut.Data C.neighborhood D.disk V D.parameter)
    {x : ℝ × ℝ} (hx : x ∈ spliceSquareBoundary) :
    Q.cap1Map T x = T.wallMap (Q.map x, 1) := by
  have hξ : Q.diskCoordinates x ∈ stdSimplexBoundary 2 :=
    Q.diskCoordinates_boundary.subset ⟨x, hx, rfl⟩
  have h := (T.cap1_parameter _ hξ.1).trans
    (T.wall_parameter _ hξ 1 (by norm_num)).symm
  rw [Q.diskCoordinates_parameter hx.1] at h
  exact h

end RauzyN4.ActualAnnularMeridian

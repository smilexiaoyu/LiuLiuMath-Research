import RauzyN4.ActualMeridianRemainderProduct
import RauzyN4.ActualMeridianPrism
import RauzyN4.CylindricalTrivialProduct

/-!
The original cutting prism and the whole-wall marked actual remainder
ball glue with the same pointwise disk parameter at both ends.  The
result is an actual circle times the marked meridian square on the
same annular neighborhood; the entire original boundary parameters
remain visible through the cyclic diagram.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMeridianClosedCylinder

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {D : ActualAnnularMeridian.Data S}
  {B : ActualMeridianBicollar.Data D}

structure Data (T : ActualMeridianMarkedCut.Data B) where
  square : ActualAnnularMeridian.RectangleData D
  remainder : ActualMeridianRemainderProduct.Data T
  diagram : (ℝ × ℝ) × ℝ → E
  cylindrical : IsCylindricalDiagram diagram spliceSquare C.neighborhood.space
  ends : ∀ x ∈ spliceSquare, diagram (x, 0) = diagram (x, 1)
  first_half : ∀ x ∈ spliceSquare, ∀ s ∈ Icc (0 : ℝ) (1 / 2),
    diagram (x, s) = square.prismMap T.cut (x, 4 * s - 1)
  second_half : ∀ x ∈ spliceSquare, ∀ s ∈ Icc (1 / 2 : ℝ) 1,
    diagram (x, s) = remainder.map (square.cap1Map T.cut x, 2 * s - 1)
  model : (Fin 3 → ℝ) × (ℝ × ℝ) → E
  product : IsPLHomeomorphOn model (Circle ×ˢ spliceSquare) C.neighborhood.space
  model_parameter : ∀ x ∈ spliceSquare, ∀ s ∈ I,
    model (stdTriangleLoop s, x) = diagram (x, s)

/-- All product data are produced from the same actual marked cut.
No whole neighborhood product, end map or untwisting is assumed. -/
theorem exists_actual_closed_cylinder (T : ActualMeridianMarkedCut.Data B) : Nonempty (Data T) := by
  obtain ⟨Q⟩ := D.exists_rectangle
  obtain ⟨R⟩ := ActualMeridianRemainderProduct.exists_actual_remainder_product T
  let A := spliceSquare ×ˢ Icc (0 : ℝ) (1 / 2)
  let p : (ℝ × ℝ) × ℝ → E := fun z => Q.prismMap T.cut (z.1, 4 * z.2 - 1)
  let q : (ℝ × ℝ) × ℝ → E := fun z => R.map (Q.cap1Map T.cut z.1, 2 * z.2 - 1)
  have hs0 : IsPLHomeomorphOn (fun s : ℝ => 4 * s - 1)
      (Icc (0 : ℝ) (1 / 2)) J := by
    simpa only [sub_eq_add_neg] using isPLHomeomorphOn_mul_add_Icc
      (m := 4) (c := -1) (a := 0) (b := 1 / 2) (a' := -1) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hs1 : IsPLHomeomorphOn (fun s : ℝ => 2 * s - 1)
      (Icc (1 / 2 : ℝ) 1) I := by
    simpa only [sub_eq_add_neg] using isPLHomeomorphOn_mul_add_Icc
      (m := 2) (c := -1) (a := 1 / 2) (b := 1) (a' := 0) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hp : IsPLHomeomorphOn p A T.cut.neighborhood.space :=
    (isHPolytope_spliceSquare.isPolyhedron.isPLHomeomorphOn_id.prodMap hs0).trans
      (Q.prism_product T.cut)
  have hq : IsPLHomeomorphOn q (spliceSquare ×ˢ Icc (1 / 2 : ℝ) 1) T.cut.remainder.space :=
    ((Q.cap1_product T.cut).prodMap hs1).trans R.product
  have hp0 (x : ℝ × ℝ) (hx : x ∈ spliceSquare) : p (x, 0) = Q.cap0Map T.cut x := by
    change Q.prismMap T.cut (x, 4 * 0 - 1) = _
    rw [show (4 : ℝ) * 0 - 1 = -1 by norm_num]
    exact Q.prism_cap0 T.cut hx
  have hpm (x : ℝ × ℝ) (hx : x ∈ spliceSquare) : p (x, 1 / 2) = Q.cap1Map T.cut x := by
    change Q.prismMap T.cut (x, 4 * (1 / 2) - 1) = _
    rw [show (4 : ℝ) * (1 / 2) - 1 = 1 by norm_num]
    exact Q.prism_cap1 T.cut hx
  have hqm (x : ℝ × ℝ) (hx : x ∈ spliceSquare) : q (x, 1 / 2) = Q.cap1Map T.cut x := by
    change R.map (Q.cap1Map T.cut x, 2 * (1 / 2) - 1) = _
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
    exact R.lower _ ((Q.cap1_product T.cut).bijOn.mapsTo hx)
  have hq1 (x : ℝ × ℝ) (hx : x ∈ spliceSquare) : q (x, 1) = Q.cap0Map T.cut x := by
    change R.map (Q.cap1Map T.cut x, 2 * 1 - 1) = _
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num,
      R.upper _ ((Q.cap1_product T.cut).bijOn.mapsTo hx)]
    exact ActualMeridianComplementaryWall.capReturn_parameter T
      (Q.diskCoordinates_product.bijOn.mapsTo hx)
  have hp0image : p '' (spliceSquare ×ˢ {(0 : ℝ)}) = T.cut.cap0 := by
    rw [prod_singleton, image_image]
    have he : EqOn (p ∘ fun x => (x, (0 : ℝ))) (Q.cap0Map T.cut) spliceSquare := hp0
    exact he.image_eq.trans (Q.cap0_product T.cut).image_eq
  have hpmimage : p '' (spliceSquare ×ˢ {(1 / 2 : ℝ)}) = T.cut.cap1 := by
    rw [prod_singleton, image_image]
    have he : EqOn (p ∘ fun x => (x, (1 / 2 : ℝ))) (Q.cap1Map T.cut) spliceSquare := hpm
    exact he.image_eq.trans (Q.cap1_product T.cut).image_eq
  have hq1image : q '' (spliceSquare ×ˢ {(1 : ℝ)}) = T.cut.cap0 := by
    rw [prod_singleton, image_image]
    have he : EqOn (q ∘ fun x => (x, (1 : ℝ))) (Q.cap0Map T.cut) spliceSquare := hq1
    exact he.image_eq.trans (Q.cap0_product T.cut).image_eq
  have hpq : EqOn p q (spliceSquare ×ˢ {(1 / 2 : ℝ)}) := by
    intro z hz
    have ht : z.2 = 1 / 2 := hz.2
    have he : z = (z.1, (1 / 2 : ℝ)) := Prod.ext rfl ht
    rw [he]
    exact (hpm z.1 hz.1).trans (hqm z.1 hz.1).symm
  let Φ := A.piecewise p q
  have hΦ : IsCylindricalDiagram Φ spliceSquare C.neighborhood.space := by
    have hh := isCylindricalDiagram_piecewise isHPolytope_spliceSquare.isPolyhedron
      hp hq hp0image hq1image hpmimage hpq T.cut.seam
    rwa [T.cut.cover] at hh
  have hΦp (x : ℝ × ℝ) (hx : x ∈ spliceSquare) (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) (1 / 2)) : Φ (x, s) = p (x, s) :=
    A.piecewise_eq_of_mem p q ⟨hx, hs⟩
  have hΦq (x : ℝ × ℝ) (hx : x ∈ spliceSquare) (s : ℝ)
      (hs : s ∈ Icc (1 / 2 : ℝ) 1) : Φ (x, s) = q (x, s) := by
    by_cases hsm : s ≤ 1 / 2
    · have he : s = 1 / 2 := le_antisymm hsm hs.1
      subst s
      exact (hΦp x hx (1 / 2) (by norm_num)).trans (hpq ⟨hx, rfl⟩)
    · apply A.piecewise_eq_of_notMem p q
      intro hh
      exact hsm hh.2.2
  have hends (x : ℝ × ℝ) (hx : x ∈ spliceSquare) : Φ (x, 0) = Φ (x, 1) :=
    ((hΦp x hx 0 (by norm_num)).trans (hp0 x hx)).trans
      ((hΦq x hx 1 (by norm_num)).trans (hq1 x hx)).symm
  obtain ⟨H, hH, hHΦ⟩ := CylindricalTrivialProduct.exists_parameter_preserving_product
    isHPolytope_spliceSquare.isPolyhedron hΦ hends
  exact ⟨⟨Q, R, Φ, hΦ, hends, hΦp, hΦq, H, hH, hHΦ⟩⟩

namespace Data

variable {T : ActualMeridianMarkedCut.Data B}

theorem meridian_slice (Y : Data T) {x : ℝ × ℝ} (hx : x ∈ spliceSquare) :
    Y.diagram (x, 1 / 4) = Y.square.map x := by
  rw [Y.first_half x hx (1 / 4) (by norm_num),
    show (4 : ℝ) * (1 / 4) - 1 = 0 by norm_num]
  exact Y.square.prism_middle T.cut hx

theorem first_half_boundary (Y : Data T) {x : ℝ × ℝ} (hx : x ∈ spliceSquareBoundary)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    Y.diagram (x, s) = T.cut.wallMap (Y.square.map x, 4 * s - 1) := by
  have hξ : Y.square.diskCoordinates x ∈ Circle :=
    Y.square.diskCoordinates_boundary.subset ⟨x, hx, rfl⟩
  have ht : 4 * s - 1 ∈ J := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [Y.first_half x hx.1 s hs]
  change T.cut.prismMap (Y.square.diskCoordinates x, 4 * s - 1) = _
  rw [← T.cut.wall_parameter _ hξ _ ht, Y.square.diskCoordinates_parameter hx.1]

theorem second_half_boundary (Y : Data T) {x : ℝ × ℝ} (hx : x ∈ spliceSquareBoundary)
    {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
    Y.diagram (x, s) =
      Y.remainder.wall.map (T.cut.wallMap (Y.square.map x, 1), 2 * s - 1) := by
  have hcap : Y.square.cap1Map T.cut x ∈ T.cut.cap1Map '' Circle :=
    (Y.square.cap1_boundary T.cut).subset ⟨x, hx, rfl⟩
  have ht : 2 * s - 1 ∈ I := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [Y.second_half x hx.1 s hs,
    Y.remainder.whole_wall ⟨hcap, ht⟩,
    Y.square.cap1_boundary_pointwise T.cut hx]

end Data

end RauzyN4.ActualMeridianClosedCylinder

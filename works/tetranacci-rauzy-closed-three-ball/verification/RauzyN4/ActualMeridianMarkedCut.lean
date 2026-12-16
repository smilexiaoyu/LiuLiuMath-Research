import RauzyN4.ActualMeridianBicollar
import RauzyN4.PrescribedProperDiskCut
import RauzyN4.ProperDiskCutSphere

/-!
The adapted actual meridian bicollar is extended to an actual small
disk prism and its literal complementary ball.  The two source
strips, the whole side parameter and both cap-boundary parameters
are retained after one internally chosen uniform width restriction.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMeridianMarkedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

structure Data
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
    {S : RelativeAnnulusSeam.Coordinates C} {D : ActualAnnularMeridian.Data S}
    (B : ActualMeridianBicollar.Data D) where
  cut : ProperDiskCut.Data C.neighborhood D.disk univ D.parameter
  width : ℝ
  width_pos : 0 < width
  width_lt_one : width < 1
  remainder_ball : IsPLBall 3 cut.remainder.space
  prism_parameter : ∀ x ∈ Circle, ∀ s ∈ J,
    cut.prismMap (x, s) = B.map (D.parameter x, width * s)
  wall_parameter : ∀ x ∈ D.parameter '' Circle, ∀ s ∈ J,
    cut.wallMap (x, s) = B.map (x, width * s)
  cap0_parameter : ∀ x ∈ Circle, cut.cap0Map x = B.map (D.parameter x, -width)
  cap1_parameter : ∀ x ∈ Circle, cut.cap1Map x = B.map (D.parameter x, width)
  wall_first : ∀ t ∈ I, ∀ s ∈ J,
    cut.wallMap (D.crossing t, s) = B.first (t, width * s)
  wall_second : ∀ t ∈ I, ∀ s ∈ J,
    cut.wallMap (S.complementMap (D.base, t), s) = B.strips.second (t, width * s)
  wall_union : cut.wall =
    (fun p : ℝ × ℝ => B.first (p.1, width * p.2)) '' Rect ∪
      (fun p : ℝ × ℝ => B.strips.second (p.1, width * p.2)) '' Rect

namespace Data

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {D : ActualAnnularMeridian.Data S}
  {B : ActualMeridianBicollar.Data D}

theorem scaled_width_mem (T : Data B) {s : ℝ} (hs : s ∈ J) : T.width * s ∈ J := by
  constructor
  · calc
      -1 ≤ -T.width := by linarith [T.width_lt_one]
      _ = T.width * (-1) := by ring
      _ ≤ T.width * s := mul_le_mul_of_nonneg_left hs.1 T.width_pos.le
  · calc
      T.width * s ≤ T.width * 1 := mul_le_mul_of_nonneg_left hs.2 T.width_pos.le
      _ ≤ 1 := by linarith [T.width_lt_one]

end Data

/-- No cut, width, complementary ball, cap identification or wall
chart is an external input.  The meridian and its adapted bicollar
are the actual constructions of the preceding two-dimensional work. -/
theorem exists_for_actual_bicollar
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    (hdim : Module.finrank ℝ E = 3)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1)
    {S : RelativeAnnulusSeam.Coordinates C} {D : ActualAnnularMeridian.Data S}
    (B : ActualMeridianBicollar.Data D) : Nonempty (Data B) := by
  letI : Finite C.neighborhood.faces := C.finite_neighborhood.to_subtype
  obtain ⟨T, κ, hκ, hκ1, hprism, hwall, hcap0, hcap1⟩ :=
    PrescribedProperDiskCut.exists_actual_cut_with_prescribed_wall
      C.neighborhood C.neighborhood_manifold hdim D.disk_homeomorph
      D.disk_in_neighborhood (D.disk_boundary.trans D.parameter_boundary.symm)
      isOpen_univ (subset_univ D.disk) B.map B.product B.middle B.in_boundary
  have hsmall {s : ℝ} (hs : s ∈ J) : κ * s ∈ J := by
    constructor
    · calc
        -1 ≤ -κ := by linarith
        _ = κ * (-1) := by ring
        _ ≤ κ * s := mul_le_mul_of_nonneg_left hs.1 hκ.le
    · calc
        κ * s ≤ κ * 1 := mul_le_mul_of_nonneg_left hs.2 hκ.le
        _ ≤ 1 := by linarith
  have hfirstRim {t : ℝ} (ht : t ∈ I) : D.crossing t ∈ D.parameter '' Circle :=
    D.parameter_boundary.symm.subset (Or.inl ⟨t, ht, rfl⟩)
  have hsecondRim {t : ℝ} (ht : t ∈ I) :
      S.complementMap (D.base, t) ∈ D.parameter '' Circle :=
    D.parameter_boundary.symm.subset (Or.inr ⟨t, ht, rfl⟩)
  have hfirst (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ J) :
      T.wallMap (D.crossing t, s) = B.first (t, κ * s) :=
    (hwall _ (hfirstRim ht) s hs).trans (B.on_first t ht (κ * s) (hsmall hs))
  have hsecond (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ J) :
      T.wallMap (S.complementMap (D.base, t), s) = B.strips.second (t, κ * s) :=
    (hwall _ (hsecondRim ht) s hs).trans (B.on_second t ht (κ * s) (hsmall hs))
  have hunion : T.wall =
      (fun p : ℝ × ℝ => B.first (p.1, κ * p.2)) '' Rect ∪
        (fun p : ℝ × ℝ => B.strips.second (p.1, κ * p.2)) '' Rect := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨⟨y, s⟩, ⟨hy, hs⟩, hxy⟩ := T.wall_product.bijOn.surjOn hx
      rcases D.parameter_boundary.subset hy with ⟨t, ht, hty⟩ | ⟨t, ht, hty⟩
      · have he : B.first (t, κ * s) = x :=
          (hfirst t ht s hs).symm.trans ((congrArg (fun y => T.wallMap (y, s)) hty).trans hxy)
        exact Or.inl ⟨(t, s), ⟨ht, hs⟩, he⟩
      · have he : B.strips.second (t, κ * s) = x :=
          (hsecond t ht s hs).symm.trans ((congrArg (fun y => T.wallMap (y, s)) hty).trans hxy)
        exact Or.inr ⟨(t, s), ⟨ht, hs⟩, he⟩
    · rintro x (⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ | ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩)
      · change B.first (t, κ * s) ∈ T.wall
        rw [← hfirst t ht s hs]
        exact T.wall_product.bijOn.mapsTo ⟨hfirstRim ht, hs⟩
      · change B.strips.second (t, κ * s) ∈ T.wall
        rw [← hsecond t ht s hs]
        exact T.wall_product.bijOn.mapsTo ⟨hsecondRim ht, hs⟩
  exact ⟨{
    cut := T
    width := κ
    width_pos := hκ
    width_lt_one := hκ1
    remainder_ball := ProperDiskCutSphere.actual_meridian_cut_is_ball
      N hN hNor hdim C hf hproper D T
    prism_parameter := hprism
    wall_parameter := hwall
    cap0_parameter := hcap0
    cap1_parameter := hcap1
    wall_first := hfirst
    wall_second := hsecond
    wall_union := hunion }⟩

/-- The original actual annulus cut produces the whole adapted
meridian cut without a meridian, bicollar or ball premise. -/
theorem exists_actual_marked_ball_cut
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    (hdim : Module.finrank ℝ E = 3)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) :
    ∃ (S : RelativeAnnulusSeam.Coordinates C) (D : ActualAnnularMeridian.Data S)
      (B : ActualMeridianBicollar.Data D), Nonempty (Data B) := by
  obtain ⟨S, D, ⟨B⟩⟩ :=
    ActualMeridianBicollar.exists_actual_meridian_with_bicollar N hN hNor C hf hproper
  exact ⟨S, D, B, exists_for_actual_bicollar N hN hNor hdim C hf hproper B⟩

end RauzyN4.ActualMeridianMarkedCut

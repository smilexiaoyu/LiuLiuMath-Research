import RauzyN4.ActualMeridianClosedCylinder

/-!
The four sides of the actual circle-times-square model are the four
original boundary annuli, with literal carrier equalities.  Each side
has an actual PL annulus parameter inherited from the same model.
No additional face product or boundary identification is an input.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.ActualMeridianComplementFaces

namespace RauzyN4.ActualMeridianBoundaryFaces

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

def leftEdge (u : ℝ) : ℝ × ℝ := (-1, 2 * u - 1)
def bottomEdge (u : ℝ) : ℝ × ℝ := (2 * u - 1, -1)
def rightEdge (u : ℝ) : ℝ × ℝ := (1, 2 * u - 1)
def topEdge (u : ℝ) : ℝ × ℝ := (1 - 2 * u, 1)

private theorem linear_interval :
    IsPLHomeomorphOn (fun u : ℝ => 2 * u - 1) I J := by
  simpa only [sub_eq_add_neg] using isPLHomeomorphOn_mul_add_Icc
    (m := 2) (c := -1) (a := 0) (b := 1) (a' := -1) (b' := 1)
    (by norm_num) (by norm_num) (by norm_num)

private theorem reverse_linear_interval :
    IsPLHomeomorphOn (fun u : ℝ => 1 - 2 * u) I J := by
  have h := CircleComplementaryParameter.reverse_parameter linear_interval
  exact h.congr (fun u _ => by change 1 - 2 * u = 2 * (1 - u) - 1; ring)

private theorem vertical_product (c : ℝ) :
    IsPLHomeomorphOn (fun u : ℝ => (c, 2 * u - 1)) I (({c} : Set ℝ) ×ˢ J) := by
  have hc : IsPiecewiseAffineOn (fun _ : ℝ => c) I :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.const ℝ ℝ c) isHPolytope_Icc
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron (hc.prod_mk linear_interval.isPiecewiseAffineOn)
  refine ⟨fun u hu => ⟨rfl, linear_interval.bijOn.mapsTo hu⟩, ?_, ?_⟩
  · intro u hu v hv he
    exact linear_interval.bijOn.injOn hu hv (congrArg Prod.snd he)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨u, hu, huy⟩ := linear_interval.bijOn.surjOn hy
    exact ⟨u, hu, Prod.ext hx.symm huy⟩

private theorem horizontal_product (c : ℝ) :
    IsPLHomeomorphOn (fun u : ℝ => (2 * u - 1, c)) I (J ×ˢ ({c} : Set ℝ)) := by
  have hc : IsPiecewiseAffineOn (fun _ : ℝ => c) I :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.const ℝ ℝ c) isHPolytope_Icc
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron (linear_interval.isPiecewiseAffineOn.prod_mk hc)
  refine ⟨fun u hu => ⟨linear_interval.bijOn.mapsTo hu, rfl⟩, ?_, ?_⟩
  · intro u hu v hv he
    exact linear_interval.bijOn.injOn hu hv (congrArg Prod.fst he)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨u, hu, hux⟩ := linear_interval.bijOn.surjOn hx
    exact ⟨u, hu, Prod.ext hux hy.symm⟩

theorem leftEdge_product : IsPLHomeomorphOn leftEdge I (({(-1 : ℝ)} : Set ℝ) ×ˢ J) :=
  vertical_product (-1)

theorem rightEdge_product : IsPLHomeomorphOn rightEdge I (({(1 : ℝ)} : Set ℝ) ×ˢ J) :=
  vertical_product 1

theorem bottomEdge_product : IsPLHomeomorphOn bottomEdge I (J ×ˢ ({(-1 : ℝ)} : Set ℝ)) :=
  horizontal_product (-1)

theorem topEdge_product : IsPLHomeomorphOn topEdge I (J ×ˢ ({(1 : ℝ)} : Set ℝ)) := by
  have h := CircleComplementaryParameter.reverse_parameter (horizontal_product 1)
  exact h.congr (fun u _ => by
    change (1 - 2 * u, (1 : ℝ)) = (2 * (1 - u) - 1, 1)
    exact Prod.ext (by ring) rfl)

theorem leftEdge_boundary {u : ℝ} (hu : u ∈ I) : leftEdge u ∈ spliceSquareBoundary := by
  change ((-1 : ℝ), 2 * u - 1) ∈ spliceSquareBoundary
  refine ⟨⟨by norm_num, linear_interval.bijOn.mapsTo hu⟩, Or.inl rfl⟩

theorem rightEdge_boundary {u : ℝ} (hu : u ∈ I) : rightEdge u ∈ spliceSquareBoundary := by
  change ((1 : ℝ), 2 * u - 1) ∈ spliceSquareBoundary
  refine ⟨⟨by norm_num, linear_interval.bijOn.mapsTo hu⟩, Or.inr (Or.inl rfl)⟩

theorem bottomEdge_boundary {u : ℝ} (hu : u ∈ I) : bottomEdge u ∈ spliceSquareBoundary := by
  change (2 * u - 1, (-1 : ℝ)) ∈ spliceSquareBoundary
  refine ⟨⟨linear_interval.bijOn.mapsTo hu, by norm_num⟩, Or.inr (Or.inr (Or.inl rfl))⟩

theorem topEdge_boundary {u : ℝ} (hu : u ∈ I) : topEdge u ∈ spliceSquareBoundary := by
  change (1 - 2 * u, (1 : ℝ)) ∈ spliceSquareBoundary
  refine ⟨⟨reverse_linear_interval.bijOn.mapsTo hu, by norm_num⟩,
    Or.inr (Or.inr (Or.inr rfl))⟩

private theorem circle_polyhedron : IsPolyhedron Circle := by
  have hC : IsPLSphere 1 Circle := by
    change IsPLSphere 1 (stdSimplexBoundary 2)
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  exact hC.isPolyhedron

private theorem face_return_product {P : Set E} {ρ : ℝ × ℝ → E} {b t : ℝ → E}
    (F : Face P ρ b t) :
    IsPLHomeomorphOn (fun p : ℝ × ℝ => F.normalized (1 - 2 * p.2, p.1))
      (I ×ˢ I) P :=
  ((isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.prodMap reverse_linear_interval).trans
    (TwoStripMonodromy.swap_rectangle 0 1 (-1) 1)).trans F.normalized_product

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {D : ActualAnnularMeridian.Data S}
  {B : ActualMeridianBicollar.Data D}
  {T : ActualMeridianMarkedCut.Data B}

/-- The two actual rectangles making up a side of the cyclic
diagram give its entire literal side image. -/
private theorem cyclic_face_image (Y : ActualMeridianClosedCylinder.Data T)
    {e : ℝ → ℝ × ℝ} (he : MapsTo e I spliceSquare)
    {P Q : Set E} {p q : ℝ × ℝ → E}
    (hp : IsPLHomeomorphOn p Rect P) (hq : IsPLHomeomorphOn q (I ×ˢ I) Q)
    (hfirst : ∀ u ∈ I, ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      Y.diagram (e u, s) = p (u, 4 * s - 1))
    (hsecond : ∀ u ∈ I, ∀ s ∈ Icc (1 / 2 : ℝ) 1,
      Y.diagram (e u, s) = q (u, 2 * s - 1)) :
    Y.model '' (Circle ×ˢ (e '' I)) = P ∪ Q := by
  apply Subset.antisymm
  · rintro x ⟨⟨z, v⟩, ⟨hz, ⟨u, hu, huv⟩⟩, hx⟩
    obtain ⟨s, hs, hsz⟩ := stdTriangleLoop_image.symm.subset hz
    have hmodel : Y.model (z, v) = Y.diagram (e u, s) := by
      change e u = v at huv
      change stdTriangleLoop s = z at hsz
      rw [← huv, ← hsz]
      exact Y.model_parameter (e u) (he hu) s hs
    by_cases hsm : s ≤ 1 / 2
    · have hwidth : 4 * s - 1 ∈ J := ⟨by linarith [hs.1], by linarith⟩
      have hh : p (u, 4 * s - 1) = x :=
        (hfirst u hu s ⟨hs.1, hsm⟩).symm.trans (hmodel.symm.trans hx)
      exact Or.inl (hh ▸ hp.bijOn.mapsTo ⟨hu, hwidth⟩)
    · have htime : 2 * s - 1 ∈ I := ⟨by linarith, by linarith [hs.2]⟩
      have hh : q (u, 2 * s - 1) = x :=
        (hsecond u hu s ⟨(lt_of_not_ge hsm).le, hs.2⟩).symm.trans
          (hmodel.symm.trans hx)
      exact Or.inr (hh ▸ hq.bijOn.mapsTo ⟨hu, htime⟩)
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, hpt⟩ := hp.bijOn.surjOn hx
      have hs : (t + 1) / 4 ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsI : (t + 1) / 4 ∈ I := ⟨hs.1, hs.2.trans (by norm_num)⟩
      refine ⟨(stdTriangleLoop ((t + 1) / 4), e u),
        ⟨stdTriangleLoop_image.subset ⟨_, hsI, rfl⟩, ⟨u, hu, rfl⟩⟩, ?_⟩
      rw [Y.model_parameter (e u) (he hu) _ hsI, hfirst u hu _ hs,
        show 4 * ((t + 1) / 4) - 1 = t by ring]
      exact hpt
    · obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, hqt⟩ := hq.bijOn.surjOn hx
      have hs : (t + 1) / 2 ∈ Icc (1 / 2 : ℝ) 1 :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsI : (t + 1) / 2 ∈ I := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩
      refine ⟨(stdTriangleLoop ((t + 1) / 2), e u),
        ⟨stdTriangleLoop_image.subset ⟨_, hsI, rfl⟩, ⟨u, hu, rfl⟩⟩, ?_⟩
      rw [Y.model_parameter (e u) (he hu) _ hsI, hsecond u hu _ hs,
        show 2 * ((t + 1) / 2) - 1 = t by ring]
      exact hqt

private theorem first_cover (T : ActualMeridianMarkedCut.Data B) :
    T.firstStrip ∪ T.firstComplement = S.trace0.space := by
  letI : Finite S.trace0.faces := S.finite_trace0.to_subtype
  have hc : T.firstComplement ⊆ S.trace0.space :=
    closure_minimal sdiff_subset (isPolyhedron_space S.trace0).isClosed
  apply Subset.antisymm
  · exact union_subset T.first_subset hc
  · intro x hx
    by_cases hstrip : x ∈ T.firstStrip
    · exact Or.inl hstrip
    · exact Or.inr (subset_closure ⟨hx, hstrip⟩)

private theorem marked_bounds {a b : ℝ}
    (hm : (a = 0 ∧ b = S.lowerLevel) ∨
      (a = S.lowerLevel ∧ b = S.upperLevel) ∨ (a = S.upperLevel ∧ b = 1)) :
    0 ≤ a ∧ a < b ∧ b ≤ 1 := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨le_rfl, S.lower_pos, (S.levels_lt.trans S.upper_lt_one).le⟩
  · exact ⟨S.lower_pos.le, S.levels_lt, S.upper_lt_one.le⟩
  · exact ⟨(S.lower_pos.trans S.levels_lt).le, S.upper_lt_one, le_rfl⟩

private theorem band_cover (T : ActualMeridianMarkedCut.Data B) {a b : ℝ}
    (hm : (a = 0 ∧ b = S.lowerLevel) ∨
      (a = S.lowerLevel ∧ b = S.upperLevel) ∨ (a = S.upperLevel ∧ b = 1)) :
    bandStrip T a b ∪ bandComplement T a b = band (S := S) a b := by
  have hs : bandStrip T a b ⊆ band (S := S) a b := by
    rw [← band_strip_trace T hm]
    exact inter_subset_left
  apply Subset.antisymm
  · exact union_subset hs (band_complement_subset T hm)
  · intro x hx
    by_cases hstrip : x ∈ bandStrip T a b
    · exact Or.inl hstrip
    · exact Or.inr (subset_closure ⟨hx, hstrip⟩)

private theorem band_product (T : ActualMeridianMarkedCut.Data B) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsPLHomeomorphOn (bandMap T a b) Rect (bandStrip T a b) := by
  have hheight : IsPLHomeomorphOn (ActualMeridianBandStrips.height a b) I (Icc a b) :=
    isPLHomeomorphOn_mul_add_Icc (m := b - a) (c := a)
      (a := 0) (b := 1) (a' := a) (b' := b) (sub_pos.mpr hab) (by ring) (by ring)
  have hsub : Icc a b ×ˢ J ⊆ Rect :=
    fun p hp => ⟨⟨ha.trans hp.1.1, hp.1.2.trans hb⟩, hp.2⟩
  have h := (hheight.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans
    (T.second_product.restrict
      (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  rw [bandStrip_eq_image T hab]
  exact h

private theorem band_image (Y : ActualMeridianClosedCylinder.Data T)
    {e : ℝ → ℝ × ℝ} (he : MapsTo e I spliceSquareBoundary)
    {a b : ℝ} (hm : (a = 0 ∧ b = S.lowerLevel) ∨
      (a = S.lowerLevel ∧ b = S.upperLevel) ∨ (a = S.upperLevel ∧ b = 1))
    {δ₀ δ₁ : ℝ → E}
    (F : Face (bandComplement T a b) (bandMap T a b) δ₀ δ₁)
    (hsquare : ∀ u ∈ I, Y.square.map (e u) =
      S.complementMap (D.base, ActualMeridianBandStrips.height a b u))
    (hrectangle : ∀ s ∈ J, ∀ u ∈ I,
      Y.remainder.wall.rectangle.map (s, ActualMeridianBandStrips.height a b u) =
        F.normalized (s, u)) :
    Y.model '' (Circle ×ˢ (e '' I)) = band (S := S) a b := by
  obtain ⟨ha, hab, hb⟩ := marked_bounds hm
  have hheight : IsPLHomeomorphOn (ActualMeridianBandStrips.height a b) I (Icc a b) :=
    isPLHomeomorphOn_mul_add_Icc (m := b - a) (c := a)
      (a := 0) (b := 1) (a' := a) (b' := b) (sub_pos.mpr hab) (by ring) (by ring)
  have htime {u : ℝ} (hu : u ∈ I) : ActualMeridianBandStrips.height a b u ∈ I :=
    ⟨ha.trans (hheight.bijOn.mapsTo hu).1, (hheight.bijOn.mapsTo hu).2.trans hb⟩
  have hfirst (u : ℝ) (hu : u ∈ I) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
      Y.diagram (e u, s) = bandMap T a b (u, 4 * s - 1) := by
    have hw : 4 * s - 1 ∈ J := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [Y.first_half_boundary (he hu) hs, hsquare u hu]
    exact T.wall_second _ (htime hu) _ hw
  have hsecond (u : ℝ) (hu : u ∈ I) (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
      Y.diagram (e u, s) = F.normalized (1 - 2 * (2 * s - 1), u) := by
    have hv : 2 * s - 1 ∈ I := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hw : 1 - 2 * (2 * s - 1) ∈ J := reverse_linear_interval.bijOn.mapsTo hv
    rw [Y.second_half_boundary (he hu) hs, hsquare u hu,
      Y.remainder.wall.second_parameter _ (htime hu) _ hv]
    exact hrectangle _ hw u hu
  exact (cyclic_face_image Y (fun u hu => (he hu).1)
    (band_product T ha hab hb) (face_return_product F) hfirst hsecond).trans (band_cover T hm)

/-- The first old boundary annulus is exactly the left side of the
same actual circle-times-square model. -/
theorem trace0_image (Y : ActualMeridianClosedCylinder.Data T) :
    Y.model '' (Circle ×ˢ (({(-1 : ℝ)} : Set ℝ) ×ˢ J)) = S.trace0.space := by
  have hfirst (u : ℝ) (hu : u ∈ I) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
      Y.diagram (leftEdge u, s) = T.firstMap (u, 4 * s - 1) := by
    rw [Y.first_half_boundary (leftEdge_boundary hu) hs]
    change T.cut.wallMap (Y.square.map (-1, 2 * u - 1), 4 * s - 1) = _
    rw [Y.square.left u hu]
    exact T.wall_first u hu _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsecond (u : ℝ) (hu : u ∈ I) (s : ℝ) (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
      Y.diagram (leftEdge u, s) =
        Y.remainder.wall.rectangle.faces.first.normalized (1 - 2 * (2 * s - 1), u) := by
    rw [Y.second_half_boundary (leftEdge_boundary hu) hs]
    change Y.remainder.wall.map
      (T.cut.wallMap (Y.square.map (-1, 2 * u - 1), 1), 2 * s - 1) = _
    rw [Y.square.left u hu]
    exact Y.remainder.wall.first_parameter u hu _
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [← leftEdge_product.image_eq]
  exact (cyclic_face_image Y (fun _ hu => (leftEdge_boundary hu).1)
    T.first_product (face_return_product Y.remainder.wall.rectangle.faces.first)
    hfirst hsecond).trans (first_cover T)

/-- The lower seam is the entire bottom side, with its original
closed carrier, rather than a new annulus chosen up to isotopy. -/
theorem seam0_image (Y : ActualMeridianClosedCylinder.Data T) :
    Y.model '' (Circle ×ˢ (J ×ˢ ({(-1 : ℝ)} : Set ℝ))) =
      S.complementMap '' (Circle ×ˢ Icc 0 S.lowerLevel) := by
  rw [← bottomEdge_product.image_eq]
  apply band_image Y (fun _ hu => bottomEdge_boundary hu) (Or.inl ⟨rfl, rfl⟩)
    Y.remainder.wall.rectangle.faces.lower
  · intro u hu
    change Y.square.map (2 * u - 1, -1) = _
    rw [show ActualMeridianBandStrips.height 0 S.lowerLevel u = S.lowerLevel * u by
      dsimp [ActualMeridianBandStrips.height]; ring]
    exact Y.square.bottom u hu
  · intro s hs u hu
    change Y.remainder.wall.rectangle.map (s, (S.lowerLevel - 0) * u + 0) = _
    rw [sub_zero, add_zero]
    exact Y.remainder.wall.rectangle.lower_band s hs u hu

/-- The second old boundary annulus is the full right side. -/
theorem trace1_image (Y : ActualMeridianClosedCylinder.Data T) :
    Y.model '' (Circle ×ˢ (({(1 : ℝ)} : Set ℝ) ×ˢ J)) = S.trace1.space := by
  rw [← rightEdge_product.image_eq, S.trace1_band]
  apply band_image Y (fun _ hu => rightEdge_boundary hu) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    Y.remainder.wall.rectangle.faces.middle
  · intro u hu
    exact Y.square.right u hu
  · intro s hs u hu
    change Y.remainder.wall.rectangle.map (s, (S.upperLevel - S.lowerLevel) * u + S.lowerLevel) = _
    rw [add_comm ((S.upperLevel - S.lowerLevel) * u) S.lowerLevel]
    exact Y.remainder.wall.rectangle.middle_band s hs u hu

/-- The upper seam is the entire top side.  Its edge parameter has
the orientation prescribed by the actual meridian square. -/
theorem seam1_image (Y : ActualMeridianClosedCylinder.Data T) :
    Y.model '' (Circle ×ˢ (J ×ˢ ({(1 : ℝ)} : Set ℝ))) =
      S.complementMap '' (Circle ×ˢ Icc S.upperLevel 1) := by
  rw [← topEdge_product.image_eq]
  apply band_image Y (fun _ hu => topEdge_boundary hu) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    Y.remainder.wall.rectangle.faces.upper
  · intro u hu
    exact Y.square.top u hu
  · intro s hs u hu
    change Y.remainder.wall.rectangle.map (s, (1 - S.upperLevel) * u + S.upperLevel) = _
    rw [add_comm ((1 - S.upperLevel) * u) S.upperLevel]
    exact Y.remainder.wall.rectangle.upper_band s hs u hu

def faceMap (Y : ActualMeridianClosedCylinder.Data T) (e : ℝ → ℝ × ℝ) :
    (Fin 3 → ℝ) × ℝ → E := fun p => Y.model (p.1, e p.2)

private theorem face_product (Y : ActualMeridianClosedCylinder.Data T)
    {e : ℝ → ℝ × ℝ} {A : Set (ℝ × ℝ)} {P : Set E}
    (he : IsPLHomeomorphOn e I A) (hA : A ⊆ spliceSquare)
    (himage : Y.model '' (Circle ×ˢ A) = P) :
    IsPLHomeomorphOn (faceMap Y e) Cylinder P := by
  have hpoly : IsPolyhedron A := by
    rw [← he.image_eq]
    exact he.isPiecewiseAffineOn.isPolyhedron_image isHPolytope_Icc.isPolyhedron
  have hh := (circle_polyhedron.isPLHomeomorphOn_id.prodMap he).trans
    (Y.product.restrict (circle_polyhedron.prod hpoly)
      (prod_mono subset_rfl hA))
  exact himage ▸ hh

theorem trace0_product (Y : ActualMeridianClosedCylinder.Data T) :
    IsPLHomeomorphOn (faceMap Y leftEdge) Cylinder S.trace0.space := by
  apply face_product Y leftEdge_product _ (trace0_image Y)
  intro p hp
  exact ⟨(show p.1 = -1 from hp.1).symm ▸ (by norm_num : (-1 : ℝ) ∈ J), hp.2⟩

theorem trace1_product (Y : ActualMeridianClosedCylinder.Data T) :
    IsPLHomeomorphOn (faceMap Y rightEdge) Cylinder S.trace1.space := by
  apply face_product Y rightEdge_product _ (trace1_image Y)
  intro p hp
  exact ⟨(show p.1 = 1 from hp.1).symm ▸ (by norm_num : (1 : ℝ) ∈ J), hp.2⟩

theorem seam0_product (Y : ActualMeridianClosedCylinder.Data T) :
    IsPLHomeomorphOn (faceMap Y bottomEdge) Cylinder
      (S.complementMap '' (Circle ×ˢ Icc 0 S.lowerLevel)) := by
  apply face_product Y bottomEdge_product _ (seam0_image Y)
  intro p hp
  exact ⟨hp.1, (show p.2 = -1 from hp.2).symm ▸ (by norm_num : (-1 : ℝ) ∈ J)⟩

theorem seam1_product (Y : ActualMeridianClosedCylinder.Data T) :
    IsPLHomeomorphOn (faceMap Y topEdge) Cylinder
      (S.complementMap '' (Circle ×ˢ Icc S.upperLevel 1)) := by
  apply face_product Y topEdge_product _ (seam1_image Y)
  intro p hp
  exact ⟨hp.1, (show p.2 = 1 from hp.2).symm ▸ (by norm_num : (1 : ℝ) ∈ J)⟩

/-- All four actual old annuli are parameterized simultaneously by
one and the same actual neighborhood product. -/
theorem four_marked_boundary_products (Y : ActualMeridianClosedCylinder.Data T) :
    IsPLHomeomorphOn (faceMap Y leftEdge) Cylinder S.trace0.space ∧
    IsPLHomeomorphOn (faceMap Y rightEdge) Cylinder S.trace1.space ∧
    IsPLHomeomorphOn (faceMap Y bottomEdge) Cylinder
      (S.complementMap '' (Circle ×ˢ Icc 0 S.lowerLevel)) ∧
    IsPLHomeomorphOn (faceMap Y topEdge) Cylinder
      (S.complementMap '' (Circle ×ˢ Icc S.upperLevel 1)) :=
  ⟨trace0_product Y, trace1_product Y, seam0_product Y, seam1_product Y⟩

end RauzyN4.ActualMeridianBoundaryFaces

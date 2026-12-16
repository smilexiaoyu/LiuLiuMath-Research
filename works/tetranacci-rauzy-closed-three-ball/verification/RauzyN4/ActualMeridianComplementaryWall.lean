import RauzyN4.ActualMeridianWallRectangle

/-!
The entire complementary wall of the actual meridian cut has a PL
product whose lower circle is the actual positive cap boundary and
whose upper pointwise map is the actual cap-return map.  All four
original annular face markings are retained through the two actual
rectangle charts constructed internally.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMeridianComplementaryWall

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Disk : Set (Fin 3 → ℝ) := stdSimplex ℝ (Fin 3)
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {D : ActualAnnularMeridian.Data S}
  {B : ActualMeridianBicollar.Data D}

def carrier (T : ActualMeridianMarkedCut.Data B) : Set E :=
  closure ((boundaryComplex 3 C.neighborhood).space \ T.cut.wall)

def capReturn (T : ActualMeridianMarkedCut.Data B) : E → E :=
  T.cut.cap0Map ∘ Function.invFunOn T.cut.cap1Map Disk

theorem capReturn_product (T : ActualMeridianMarkedCut.Data B) :
    IsPLHomeomorphOn (capReturn T) T.cut.cap1 T.cut.cap0 :=
  T.cut.cap1_product.symm.trans T.cut.cap0_product

theorem capReturn_parameter (T : ActualMeridianMarkedCut.Data B) {z : Fin 3 → ℝ}
    (hz : z ∈ Disk) : capReturn T (T.cut.cap1Map z) = T.cut.cap0Map z := by
  change T.cut.cap0Map (Function.invFunOn T.cut.cap1Map Disk (T.cut.cap1Map z)) = _
  rw [T.cut.cap1_product.bijOn.invOn_invFunOn.1 hz]

theorem capReturn_wall (T : ActualMeridianMarkedCut.Data B) {x : E}
    (hx : x ∈ D.parameter '' Circle) :
    capReturn T (T.cut.wallMap (x, 1)) = T.cut.wallMap (x, -1) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hp : T.cut.wallMap (D.parameter z, 1) = T.cut.cap1Map z :=
    (T.cut.wall_parameter z hz 1 (by norm_num)).trans (T.cut.cap1_parameter z hz.1).symm
  rw [hp, capReturn_parameter T hz.1]
  exact (T.cut.cap0_parameter z hz.1).trans
    (T.cut.wall_parameter z hz (-1) (by norm_num)).symm

structure Data (T : ActualMeridianMarkedCut.Data B) where
  rectangle : ActualMeridianComplementFaces.WallRectangle T
  map : E × ℝ → E
  product : IsPLHomeomorphOn map ((T.cut.cap1Map '' Circle) ×ˢ I) (carrier T)
  lower : ∀ x ∈ T.cut.cap1Map '' Circle, map (x, 0) = x
  upper : ∀ x ∈ T.cut.cap1Map '' Circle, map (x, 1) = capReturn T x
  first_parameter : ∀ u ∈ I, ∀ v ∈ I,
    map (T.cut.wallMap (D.crossing u, 1), v) = rectangle.faces.first.normalized (1 - 2 * v, u)
  second_parameter : ∀ u ∈ I, ∀ v ∈ I,
    map (T.cut.wallMap (S.complementMap (D.base, u), 1), v) = rectangle.map (1 - 2 * v, u)

/-- The actual four face charts produce the whole wall map; neither
the wall product nor a cap-boundary identification is external input. -/
theorem exists_actual_complementary_wall (T : ActualMeridianMarkedCut.Data B) :
    Nonempty (Data T) := by
  obtain ⟨R⟩ := ActualMeridianComplementFaces.exists_actual_wall_rectangle T
  let A : ℝ × ℝ → E := fun p => R.faces.first.normalized (p.2, p.1)
  let G : ℝ × ℝ → E := fun p => R.map (p.2, p.1)
  have hA : IsPLHomeomorphOn A Rect T.firstComplement :=
    (TwoStripMonodromy.swap_rectangle 0 1 (-1) 1).trans R.faces.first.normalized_product
  have hG : IsPLHomeomorphOn G Rect T.secondComplement :=
    (TwoStripMonodromy.swap_rectangle 0 1 (-1) 1).trans R.product
  have hA0 : TwoStripMonodromy.endImage A 0 = T.levelComplement 0 :=
    R.faces.first.normalized_edge_lower R.faces.arcs.end0.product
  have hA1 : TwoStripMonodromy.endImage A 1 = T.levelComplement 1 :=
    R.faces.first.normalized_edge_upper R.faces.arcs.end1.product
  have hmeet : T.firstComplement ∩ T.secondComplement =
      TwoStripMonodromy.endImage A 0 ∪ TwoStripMonodromy.endImage A 1 := by
    rw [hA0, hA1]
    exact T.complementary_faces_meet
  obtain ⟨ω, hX, hω, -, hωA, hωG⟩ := TwoStripBicollar.bicollar_of_aligned_strips hA hG
    (fun s hs => (R.end0 s hs).symm) (fun s hs => (R.end1 s hs).symm) hmeet
  let X : Set E := TwoStripBicollar.coreImage A ∪ TwoStripBicollar.coreImage G
  have hω' : IsPLHomeomorphOn ω (X ×ˢ J) (carrier T) := by
    unfold carrier
    rw [T.complementary_wall_cover]
    exact hω
  have hXpoly : IsPolyhedron X := hX.isPolyhedron
  have hFirstRim (u : ℝ) (hu : u ∈ I) : D.crossing u ∈ D.parameter '' Circle :=
    D.parameter_boundary.symm.subset (Or.inl ⟨u, hu, rfl⟩)
  have hSecondRim (u : ℝ) (hu : u ∈ I) :
      S.complementMap (D.base, u) ∈ D.parameter '' Circle :=
    D.parameter_boundary.symm.subset (Or.inr ⟨u, hu, rfl⟩)
  have hAplus (u : ℝ) (hu : u ∈ I) :
      ω (A (u, 0), 1) = T.cut.wallMap (D.crossing u, 1) :=
    (hωA u hu 1 (by norm_num)).trans
      ((R.faces.first.normalized_plus hu).trans (T.wall_first u hu 1 (by norm_num)).symm)
  have hAminus (u : ℝ) (hu : u ∈ I) :
      ω (A (u, 0), -1) = T.cut.wallMap (D.crossing u, -1) :=
    (hωA u hu (-1) (by norm_num)).trans
      ((R.faces.first.normalized_minus hu).trans (T.wall_first u hu (-1) (by norm_num)).symm)
  have hGplus (u : ℝ) (hu : u ∈ I) :
      ω (G (u, 0), 1) = T.cut.wallMap (S.complementMap (D.base, u), 1) :=
    (hωG u hu 1 (by norm_num)).trans
      ((R.plus u hu).trans (T.wall_second u hu 1 (by norm_num)).symm)
  have hGminus (u : ℝ) (hu : u ∈ I) :
      ω (G (u, 0), -1) = T.cut.wallMap (S.complementMap (D.base, u), -1) :=
    (hωG u hu (-1) (by norm_num)).trans
      ((R.minus u hu).trans (T.wall_second u hu (-1) (by norm_num)).symm)
  let plus : E → E := fun x => ω (x, 1)
  have hplusImage : plus '' X = T.cut.cap1Map '' Circle := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · apply T.cut.cap1_boundary.symm.subset
        exact ⟨(D.crossing u, 1), ⟨hFirstRim u hu, rfl⟩, (hAplus u hu).symm⟩
      · apply T.cut.cap1_boundary.symm.subset
        exact ⟨(S.complementMap (D.base, u), 1), ⟨hSecondRim u hu, rfl⟩,
          (hGplus u hu).symm⟩
    · intro y hy
      obtain ⟨⟨x, v⟩, ⟨hx, hv⟩, hxy⟩ := T.cut.cap1_boundary.subset hy
      have hv1 : v = 1 := hv
      subst v
      rcases D.parameter_boundary.subset hx with ⟨u, hu, hux⟩ | ⟨u, hu, hux⟩
      · refine ⟨A (u, 0), Or.inl ⟨u, hu, rfl⟩, ?_⟩
        exact (hAplus u hu).trans
          ((congrArg (fun x => T.cut.wallMap (x, 1)) hux).trans hxy)
      · refine ⟨G (u, 0), Or.inr ⟨u, hu, rfl⟩, ?_⟩
        exact (hGplus u hu).trans
          ((congrArg (fun x => T.cut.wallMap (x, 1)) hux).trans hxy)
  have hplusSource : X ×ˢ {(1 : ℝ)} ⊆ X ×ˢ J := by
    intro p hp
    exact ⟨hp.1, (show p.2 = 1 from hp.2).symm ▸ (by norm_num)⟩
  have hplus' := (hXpoly.isPLHomeomorphOn_prod_const (1 : ℝ)).trans
    (hω'.restrict (hXpoly.prod (isHPolytope_singleton (1 : ℝ)).isPolyhedron) hplusSource)
  have hplusSet : ω '' (X ×ˢ {(1 : ℝ)}) = plus '' X := by
    rw [prod_singleton, image_image]
  have hplus : IsPLHomeomorphOn plus X (T.cut.cap1Map '' Circle) :=
    (hplusSet.trans hplusImage) ▸ hplus'
  have hreturn (x : E) (hx : x ∈ X) : ω (x, -1) = capReturn T (plus x) := by
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact (hAminus u hu).trans
        ((capReturn_wall T (hFirstRim u hu)).symm.trans (congrArg (capReturn T) (hAplus u hu).symm))
    · exact (hGminus u hu).trans
        ((capReturn_wall T (hSecondRim u hu)).symm.trans (congrArg (capReturn T) (hGplus u hu).symm))
  have ht0 : IsPLHomeomorphOn (fun v : ℝ => 2 * v - 1) I J := by
    simpa only [sub_eq_add_neg] using isPLHomeomorphOn_mul_add_Icc
      (m := 2) (c := -1) (a := 0) (b := 1) (a' := -1) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have ht : IsPLHomeomorphOn (fun v : ℝ => 1 - 2 * v) I J :=
    (CircleComplementaryParameter.reverse_parameter ht0).congr
      (fun v _ => by change 1 - 2 * v = 2 * (1 - v) - 1; ring)
  let w : E × ℝ → E := ω ∘ Prod.map (Function.invFunOn plus X) (fun v : ℝ => 1 - 2 * v)
  have hw : IsPLHomeomorphOn w ((T.cut.cap1Map '' Circle) ×ˢ I) (carrier T) :=
    (hplus.symm.prodMap ht).trans hω'
  have hw0 (x : E) (hx : x ∈ T.cut.cap1Map '' Circle) : w (x, 0) = x := by
    change ω (Function.invFunOn plus X x, 1 - 2 * 0) = x
    rw [show (1 : ℝ) - 2 * 0 = 1 by norm_num]
    exact hplus.bijOn.invOn_invFunOn.2 hx
  have hw1 (x : E) (hx : x ∈ T.cut.cap1Map '' Circle) : w (x, 1) = capReturn T x := by
    change ω (Function.invFunOn plus X x, 1 - 2 * 1) = capReturn T x
    rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num]
    exact (hreturn _ (hplus.symm.bijOn.mapsTo hx)).trans
      (congrArg (capReturn T) (hplus.bijOn.invOn_invFunOn.2 hx))
  have hwA (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) :
      w (T.cut.wallMap (D.crossing u, 1), v) = R.faces.first.normalized (1 - 2 * v, u) := by
    have hx : A (u, 0) ∈ X := Or.inl ⟨u, hu, rfl⟩
    have hi : Function.invFunOn plus X (T.cut.wallMap (D.crossing u, 1)) = A (u, 0) := by
      rw [← hAplus u hu]
      exact hplus.bijOn.invOn_invFunOn.1 hx
    change ω (Function.invFunOn plus X (T.cut.wallMap (D.crossing u, 1)), 1 - 2 * v) = _
    rw [hi]
    exact hωA u hu _ (ht.bijOn.mapsTo hv)
  have hwG (u : ℝ) (hu : u ∈ I) (v : ℝ) (hv : v ∈ I) :
      w (T.cut.wallMap (S.complementMap (D.base, u), 1), v) = R.map (1 - 2 * v, u) := by
    have hx : G (u, 0) ∈ X := Or.inr ⟨u, hu, rfl⟩
    have hi : Function.invFunOn plus X (T.cut.wallMap (S.complementMap (D.base, u), 1)) = G (u, 0) := by
      rw [← hGplus u hu]
      exact hplus.bijOn.invOn_invFunOn.1 hx
    change ω (Function.invFunOn plus X (T.cut.wallMap (S.complementMap (D.base, u), 1)), 1 - 2 * v) = _
    rw [hi]
    exact hωG u hu _ (ht.bijOn.mapsTo hv)
  exact ⟨⟨R, w, hw, hw0, hw1, hwA, hwG⟩⟩

end RauzyN4.ActualMeridianComplementaryWall

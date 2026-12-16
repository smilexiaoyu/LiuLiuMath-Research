import RauzyN4.ActualMeridianBicollar

/-!
Restrict the actual adapted meridian wall to its four original
annular bands after the single width chosen by the actual disk cut.
The maps and shared end parameters are literal affine restrictions.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMeridianBandStrips

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J

def height (a b t : ℝ) : ℝ := (b - a) * t + a

def strip (B : ℝ × ℝ → E) (a b κ : ℝ) : ℝ × ℝ → E :=
  fun p => B (height a b p.1, κ * p.2)

def annulus (g : (Fin 3 → ℝ) × ℝ → E) (a b : ℝ) :
    (Fin 3 → ℝ) × ℝ → E := fun p => g (p.1, height a b p.2)

theorem height_zero (a b : ℝ) : height a b 0 = a := by simp only [height, mul_zero, zero_add]
theorem height_one (a b : ℝ) : height a b 1 = b := by dsimp [height]; ring

theorem strip_zero (B : ℝ × ℝ → E) (a b κ s : ℝ) :
    strip B a b κ (0, s) = B (a, κ * s) := by
  change B (height a b 0, κ * s) = _
  rw [height_zero]

theorem strip_one (B : ℝ × ℝ → E) (a b κ s : ℝ) :
    strip B a b κ (1, s) = B (b, κ * s) := by
  change B (height a b 1, κ * s) = _
  rw [height_one]

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

private theorem height_product {a b : ℝ} (hab : a < b) :
    IsPLHomeomorphOn (height a b) I (Icc a b) :=
  isPLHomeomorphOn_mul_add_Icc (m := b - a) (c := a)
    (a := 0) (b := 1) (a' := a) (b' := b) (sub_pos.mpr hab) (by ring) (by ring)

private theorem width_product {κ : ℝ} (hκ : 0 < κ) :
    IsPLHomeomorphOn (fun s : ℝ => κ * s) J (Icc (-κ) κ) := by
  have hh := isPLHomeomorphOn_mul_add_Icc (m := κ) (c := 0)
    (a := -1) (b := 1) (a' := -κ) (b' := κ) hκ (by ring) (by ring)
  exact hh.congr (fun s _ => by change κ * s = κ * s + 0; rw [add_zero])

/-- The actual finite band complex is produced here.  Its intrinsic
boundary is precisely the two prescribed old level circles. -/
theorem exists_actual_band_strip
    {Q V : Set E} {g : (Fin 3 → ℝ) × ℝ → E} {B : ℝ × ℝ → E}
    (hg : IsPLHomeomorphOn g Cylinder Q) (hB : IsPLHomeomorphOn B Rect V)
    {a b κ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hκ : 0 < κ) (hκ1 : κ < 1)
    (hBand : ∀ p ∈ Rect, B p ∈ g '' (Circle ×ˢ Icc a b) ↔ p.1 ∈ Icc a b)
    (hleft : ∀ p ∈ Rect, B p ∈ g '' (Circle ×ˢ {a}) ↔ p.1 = a)
    (hright : ∀ p ∈ Rect, B p ∈ g '' (Circle ×ˢ {b}) ↔ p.1 = b) :
    ∃ (K : Geometry.SimplicialComplex ℝ E) (hKfin : K.faces.Finite) (W : Set E),
      letI := hKfin.to_subtype
      K.space = g '' (Circle ×ˢ Icc a b) ∧
      IsCombinatorialManifoldWithBoundary 2 K ∧
      IsPLHomeomorphOn (annulus g a b) Cylinder K.space ∧
      (boundaryComplex 2 K).space =
        g '' (Circle ×ˢ {a}) ∪ g '' (Circle ×ˢ {b}) ∧
      IsPLHomeomorphOn (strip B a b κ) Rect W ∧ W ⊆ K.space ∧
      (∀ p ∈ Rect, strip B a b κ p ∈ (boundaryComplex 2 K).space ↔
        p.1 = 0 ∨ p.1 = 1) ∧
      (∀ s ∈ J, strip B a b κ (0, s) ∈ g '' (Circle ×ˢ {a})) ∧
      ∀ s ∈ J, strip B a b κ (1, s) ∈ g '' (Circle ×ˢ {b}) := by
  have hheight := height_product hab
  have hwidth := width_product hκ
  have hsub : Icc a b ×ˢ Icc (-κ) κ ⊆ Rect := by
    intro p hp
    exact ⟨⟨ha.trans hp.1.1, hp.1.2.trans hb⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  let W : Set E := B '' (Icc a b ×ˢ Icc (-κ) κ)
  have hstrip : IsPLHomeomorphOn (strip B a b κ) Rect W :=
    (hheight.prodMap hwidth).trans
      (hB.restrict (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  have hsource : Circle ×ˢ Icc a b ⊆ Cylinder :=
    fun p hp => ⟨hp.1, ha.trans hp.2.1, hp.2.2.trans hb⟩
  have hgR := hg.restrict
    (circle_isPLSphere.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsource
  have hφ : IsPLHomeomorphOn (annulus g a b) Cylinder
      (g '' (Circle ×ˢ Icc a b)) :=
    (circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_id.prodMap hheight).trans hgR
  have hpoly : IsPolyhedron (g '' (Circle ×ˢ Icc a b)) :=
    hgR.isPiecewiseAffineOn.isPolyhedron_image
      (circle_isPLSphere.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
  obtain ⟨K, hKfin, hKspace⟩ := hpoly.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hφK : IsPLHomeomorphOn (annulus g a b) Cylinder K.space := hKspace.symm ▸ hφ
  obtain ⟨hK, hKbd⟩ :=
    PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hφK
  have hbd : (boundaryComplex 2 K).space =
      g '' (Circle ×ˢ {a}) ∪ g '' (Circle ×ˢ {b}) := by
    rw [hKbd]
    apply Subset.antisymm
    · rintro y ⟨p, hp, hpy⟩
      rcases hp.2 with h0 | h1
      · refine Or.inl ⟨(p.1, a), ⟨hp.1, rfl⟩, ?_⟩
        change g (p.1, a) = y
        change g (p.1, height a b p.2) = y at hpy
        rwa [h0, height_zero] at hpy
      · refine Or.inr ⟨(p.1, b), ⟨hp.1, rfl⟩, ?_⟩
        change g (p.1, b) = y
        change g (p.1, height a b p.2) = y at hpy
        rwa [h1, height_one] at hpy
    · rintro y (⟨p, hp, hpy⟩ | ⟨p, hp, hpy⟩)
      · refine ⟨(p.1, 0), ⟨hp.1, Or.inl rfl⟩, ?_⟩
        change g (p.1, height a b 0) = y
        rw [height_zero]
        have hp' : p = (p.1, a) := Prod.ext rfl hp.2
        exact (congrArg g hp').symm.trans hpy
      · refine ⟨(p.1, 1), ⟨hp.1, Or.inr rfl⟩, ?_⟩
        change g (p.1, height a b 1) = y
        rw [height_one]
        have hp' : p = (p.1, b) := Prod.ext rfl hp.2
        exact (congrArg g hp').symm.trans hpy
  have hW : W ⊆ K.space := by
    rw [hKspace]
    rintro y ⟨p, hp, rfl⟩
    exact (hBand p (hsub hp)).mpr hp.1
  have hscaled (p : ℝ × ℝ) (hp : p ∈ Rect) :
      (height a b p.1, κ * p.2) ∈ Rect :=
    hsub ⟨hheight.bijOn.mapsTo hp.1, hwidth.bijOn.mapsTo hp.2⟩
  have hleft' (p : ℝ × ℝ) (hp : p ∈ Rect) :
      strip B a b κ p ∈ g '' (Circle ×ˢ {a}) ↔ p.1 = 0 := by
    change B (height a b p.1, κ * p.2) ∈ _ ↔ _
    rw [hleft _ (hscaled p hp)]
    constructor
    · intro hh
      exact hheight.bijOn.injOn hp.1 (by norm_num) (hh.trans (height_zero a b).symm)
    · intro hh
      rw [hh, height_zero]
  have hright' (p : ℝ × ℝ) (hp : p ∈ Rect) :
      strip B a b κ p ∈ g '' (Circle ×ˢ {b}) ↔ p.1 = 1 := by
    change B (height a b p.1, κ * p.2) ∈ _ ↔ _
    rw [hright _ (hscaled p hp)]
    constructor
    · intro hh
      exact hheight.bijOn.injOn hp.1 (by norm_num) (hh.trans (height_one a b).symm)
    · intro hh
      rw [hh, height_one]
  exact ⟨K, hKfin, W, hKspace, hK, hφK, hbd, hstrip, hW,
    fun p hp => by rw [hbd, mem_union, hleft' p hp, hright' p hp],
    fun s hs => (hleft' (0, s) ⟨by norm_num, hs⟩).mpr rfl,
    fun s hs => (hright' (1, s) ⟨by norm_num, hs⟩).mpr rfl⟩

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {D : ActualAnnularMeridian.Data S}

private theorem second_levels (A : ActualMeridianBicollar.Data D) :
    (∀ p ∈ Rect, A.strips.second p ∈ S.complementMap '' (Circle ×ˢ {(0 : ℝ)}) ↔ p.1 = 0) ∧
    (∀ p ∈ Rect, A.strips.second p ∈ S.complementMap '' (Circle ×ˢ {S.lowerLevel}) ↔
      p.1 = S.lowerLevel) ∧
    (∀ p ∈ Rect, A.strips.second p ∈ S.complementMap '' (Circle ×ˢ {S.upperLevel}) ↔
      p.1 = S.upperLevel) ∧
    ∀ p ∈ Rect, A.strips.second p ∈ S.complementMap '' (Circle ×ˢ {(1 : ℝ)}) ↔ p.1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [← S.seam0_trace0, mem_inter_iff, A.strips.second_lower p hp,
      A.strips.second_trace0 p hp]
    constructor
    · rintro ⟨ht, h0 | h1⟩
      · exact h0
      · have hh := ht.2
        rw [h1] at hh
        exact False.elim (not_le_of_gt (S.levels_lt.trans S.upper_lt_one) hh)
    · intro h0
      refine ⟨?_, Or.inl h0⟩
      rw [h0]
      exact ⟨le_rfl, S.lower_pos.le⟩
  · intro p hp
    rw [← S.seam0_trace1, mem_inter_iff, A.strips.second_lower p hp,
      A.strips.second_middle p hp]
    constructor
    · intro h
      exact le_antisymm h.1.2 h.2.1
    · intro he
      rw [he]
      exact ⟨⟨S.lower_pos.le, le_rfl⟩, ⟨le_rfl, S.levels_lt.le⟩⟩
  · intro p hp
    rw [← S.seam1_trace1, mem_inter_iff, A.strips.second_upper p hp,
      A.strips.second_middle p hp]
    constructor
    · intro h
      exact le_antisymm h.2.2 h.1.1
    · intro he
      rw [he]
      exact ⟨⟨le_rfl, S.upper_lt_one.le⟩, ⟨S.levels_lt.le, le_rfl⟩⟩
  · intro p hp
    rw [← S.seam1_trace0, mem_inter_iff, A.strips.second_upper p hp,
      A.strips.second_trace0 p hp]
    constructor
    · rintro ⟨ht, h0 | h1⟩
      · have hh := ht.1
        rw [h0] at hh
        exact False.elim (not_le_of_gt (S.lower_pos.trans S.levels_lt) hh)
      · exact h1
    · intro h1
      refine ⟨?_, Or.inr h1⟩
      rw [h1]
      exact ⟨S.upper_lt_one.le, le_rfl⟩

/-- Each of the three actual complementary bands has its internally
constructed finite annulus and strictly proper restricted strip. -/
theorem three_actual_bands (A : ActualMeridianBicollar.Data D)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    (∀ a b : ℝ, (a = 0 ∧ b = S.lowerLevel) ∨
        (a = S.lowerLevel ∧ b = S.upperLevel) ∨ (a = S.upperLevel ∧ b = 1) →
      ∃ (K : Geometry.SimplicialComplex ℝ E) (hKfin : K.faces.Finite) (W : Set E),
        letI := hKfin.to_subtype
        K.space = S.complementMap '' (Circle ×ˢ Icc a b) ∧
        IsCombinatorialManifoldWithBoundary 2 K ∧
        IsPLHomeomorphOn (annulus S.complementMap a b) Cylinder K.space ∧
        (boundaryComplex 2 K).space =
          S.complementMap '' (Circle ×ˢ {a}) ∪ S.complementMap '' (Circle ×ˢ {b}) ∧
        IsPLHomeomorphOn (strip A.strips.second a b κ) Rect W ∧ W ⊆ K.space ∧
        (∀ p ∈ Rect, strip A.strips.second a b κ p ∈ (boundaryComplex 2 K).space ↔
          p.1 = 0 ∨ p.1 = 1) ∧
        (∀ s ∈ J, strip A.strips.second a b κ (0, s) ∈ S.complementMap '' (Circle ×ˢ {a})) ∧
        ∀ s ∈ J, strip A.strips.second a b κ (1, s) ∈ S.complementMap '' (Circle ×ˢ {b})) := by
  obtain ⟨h0, ha, hb, h1⟩ := second_levels A
  intro a b hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact exists_actual_band_strip S.complement_product A.strips.second_homeomorph
      le_rfl S.lower_pos (S.levels_lt.trans S.upper_lt_one).le hκ hκ1
      A.strips.second_lower h0 ha
  · apply exists_actual_band_strip S.complement_product A.strips.second_homeomorph
      S.lower_pos.le S.levels_lt S.upper_lt_one.le hκ hκ1 _ ha hb
    intro p hp
    rw [← S.trace1_band]
    exact A.strips.second_middle p hp
  · exact exists_actual_band_strip S.complement_product A.strips.second_homeomorph
      (S.lower_pos.trans S.levels_lt).le S.upper_lt_one le_rfl hκ hκ1
      A.strips.second_upper hb h1

/-- The first strip is uniformly narrowed in its actual original
trace, with its two ends still exactly the second strip's ends. -/
theorem first_actual_band (A : ActualMeridianBicollar.Data D)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ W : Set E, IsPLHomeomorphOn (strip A.first 0 1 κ) Rect W ∧ W ⊆ S.trace0.space ∧
      (∀ p ∈ Rect, strip A.first 0 1 κ p ∈ (boundaryComplex 2 S.trace0).space ↔
        p.1 = 0 ∨ p.1 = 1) ∧
      (∀ t ∈ I, strip A.first 0 1 κ (t, 0) = D.crossing t) ∧
      (∀ s ∈ J, strip A.first 0 1 κ (0, s) = A.strips.second (0, κ * s)) ∧
      ∀ s ∈ J, strip A.first 0 1 κ (1, s) = A.strips.second (1, κ * s) := by
  have hwidth := width_product hκ
  have hsmall : Icc (-κ) κ ⊆ J := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hsource : I ×ˢ Icc (-κ) κ ⊆ Rect := fun p hp => ⟨hp.1, hsmall hp.2⟩
  have hh : IsPLHomeomorphOn (strip A.first 0 1 κ) Rect
      (A.first '' (I ×ˢ Icc (-κ) κ)) :=
    ((height_product zero_lt_one).prodMap hwidth).trans
      (A.first_homeomorph.restrict
        (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsource)
  refine ⟨_, hh, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨p, hp, rfl⟩
    exact A.strips.first_in_trace (A.first_homeomorph.bijOn.mapsTo (hsource hp))
  · intro p hp
    have he : height 0 1 p.1 = p.1 := by dsimp [height]; ring
    change A.first (height 0 1 p.1, κ * p.2) ∈ _ ↔ _
    rw [he]
    exact A.first_proper (p.1, κ * p.2) ⟨hp.1, hsmall (hwidth.bijOn.mapsTo hp.2)⟩
  · intro t ht
    change A.first (height 0 1 t, κ * 0) = _
    rw [mul_zero, show height 0 1 t = t by dsimp [height]; ring]
    exact A.first_center t ht
  · intro s hs
    rw [strip_zero]
    exact A.first_end0 (κ * s) (hsmall (hwidth.bijOn.mapsTo hs))
  · intro s hs
    rw [strip_one]
    exact A.first_end1 (κ * s) (hsmall (hwidth.bijOn.mapsTo hs))

/-- Shared end parameters remain literal, including after the same
actual positive width is used on every band. -/
theorem shared_parameters (A : ActualMeridianBicollar.Data D)
    (κ s : ℝ) :
    strip A.strips.second 0 S.lowerLevel κ (1, s) =
      strip A.strips.second S.lowerLevel S.upperLevel κ (0, s) ∧
    strip A.strips.second S.lowerLevel S.upperLevel κ (1, s) =
      strip A.strips.second S.upperLevel 1 κ (0, s) := by
  constructor <;> rw [strip_zero, strip_one]

end RauzyN4.ActualMeridianBandStrips

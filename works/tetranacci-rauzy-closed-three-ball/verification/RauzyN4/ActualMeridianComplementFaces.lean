import RauzyN4.ActualMeridianCutTrace

/-!
The four literal complementary faces of the actual marked meridian
cut have mutually compatible rectangle coordinates.  The four shared
circle-complement parameters and all four disk charts are constructed
internally from the same actual cut and its original band markings.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.AnnularStripComplement

namespace RauzyN4.ActualMeridianComplementFaces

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

/-- Both horizontal parameters run from the negative-width end to
the positive-width end.  This convention makes shared edges agree
pointwise when adjacent original annuli are put back together. -/
structure Face (P : Set E) (ρ : ℝ × ℝ → E) (b t : ℝ → E) where
  map : ℝ × ℝ → E
  product : IsPLHomeomorphOn map spliceSquare P
  minus : ∀ u ∈ I, map (-1, 2 * u - 1) = ρ (u, -1)
  plus : ∀ u ∈ I, map (1, 2 * u - 1) = ρ (u, 1)
  lower : ∀ u ∈ I, map (2 * u - 1, -1) = b u
  upper : ∀ u ∈ I, map (2 * u - 1, 1) = t u

private theorem exists_face
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {φ : (Fin 3 → ℝ) × ℝ → E} (hφ : IsPLHomeomorphOn φ Cylinder K.space)
    {W : Set E} {ρ : ℝ × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ Rect W) (hWK : W ⊆ K.space)
    (hproper : ∀ p ∈ Rect, ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1)
    (h₀ : ∀ s ∈ J, ρ (0, s) ∈ φ '' (Circle ×ˢ {(0 : ℝ)}))
    (h₁ : ∀ s ∈ J, ρ (1, s) ∈ φ '' (Circle ×ˢ {(1 : ℝ)}))
    {b t : ℝ → E}
    (hb : IsPLHomeomorphOn b I (closure ((φ '' (Circle ×ˢ {(0 : ℝ)})) \ endArc ρ 0)))
    (ht : IsPLHomeomorphOn t I (closure ((φ '' (Circle ×ˢ {(1 : ℝ)})) \ endArc ρ 1)))
    (hb0 : b 0 = ρ (0, -1)) (hb1 : b 1 = ρ (0, 1))
    (ht0 : t 0 = ρ (1, -1)) (ht1 : t 1 = ρ (1, 1)) :
    Nonempty (Face (closure (K.space \ W)) ρ b t) := by
  have htr := CircleComplementaryParameter.reverse_parameter ht
  have htr0 : (fun u : ℝ => t (1 - u)) 0 = ρ (1, 1) := by
    simpa only [sub_zero] using ht1
  have htr1 : (fun u : ℝ => t (1 - u)) 1 = ρ (1, -1) := by
    simpa only [sub_self] using ht0
  obtain ⟨G, hG, hGl, hGb, hGr, hGt⟩ :=
    AnnularStripRectangle.exists_for_actual_annulus K hφ hρ hWK hproper h₀ h₁
      hb htr hb0 hb1 htr0 htr1
  refine ⟨⟨G, hG, hGl, hGr, hGb, ?_⟩⟩
  intro u hu
  have hv : 1 - u ∈ I := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hh := hGt (1 - u) hv
  change G (1 - 2 * (1 - u), 1) = t (1 - (1 - u)) at hh
  rw [show 1 - 2 * (1 - u) = 2 * u - 1 by ring,
    show 1 - (1 - u) = u by ring] at hh
  exact hh

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {D : ActualAnnularMeridian.Data S}
  {B : ActualMeridianBicollar.Data D}

def band (a b : ℝ) : Set E := S.complementMap '' (Circle ×ˢ Icc a b)
def bandMap (T : ActualMeridianMarkedCut.Data B) (a b : ℝ) : ℝ × ℝ → E :=
  ActualMeridianBandStrips.strip B.strips.second a b T.width
def bandStrip (T : ActualMeridianMarkedCut.Data B) (a b : ℝ) : Set E := bandMap T a b '' Rect
def bandComplement (T : ActualMeridianMarkedCut.Data B) (a b : ℝ) : Set E := closure (band (S := S) a b \ bandStrip T a b)

structure ArcAt (T : ActualMeridianMarkedCut.Data B) (c : ℝ) where
  map : ℝ → E
  product : IsPLHomeomorphOn map I (T.levelComplement c)
  minus : map 0 = T.secondMap (c, -1)
  plus : map 1 = T.secondMap (c, 1)

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

private theorem level_parameter (T : ActualMeridianMarkedCut.Data B) {c : ℝ} (hc : c ∈ I) :
    IsPLHomeomorphOn (fun s : ℝ => T.secondMap (c, s)) J (endArc T.secondMap c) := by
  have hi := isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const c (P := J)
  have hs := TwoStripMonodromy.swap_rectangle (-1) 1 c c
  rw [Icc_self] at hs
  have hp : IsPLHomeomorphOn (fun s : ℝ => (c, s)) J (({c} : Set ℝ) ×ˢ J) := hi.trans hs
  have hsub : ({c} : Set ℝ) ×ˢ J ⊆ Rect := by
    intro p h
    exact ⟨(show p.1 = c from h.1).symm ▸ hc, h.2⟩
  have hh := hp.trans (T.second_product.restrict
    ((isHPolytope_singleton c).isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  have he : T.secondMap '' (({c} : Set ℝ) ×ˢ J) = endArc T.secondMap c := by
    rw [← hp.image_eq, image_image]
    rfl
  exact he ▸ hh

private theorem exists_arc_at (T : ActualMeridianMarkedCut.Data B) {c : ℝ} (hc : c ∈ I)
    (hend : ∀ s ∈ J, T.secondMap (c, s) ∈ S.complementMap '' (Circle ×ˢ {c})) :
    Nonempty (ArcAt T c) := by
  have hsub : Circle ×ˢ {c} ⊆ Cylinder := by
    intro p hp
    exact ⟨hp.1, (show p.2 = c from hp.2).symm ▸ hc⟩
  have hC : IsPLSphere 1 (S.complementMap '' (Circle ×ˢ {c})) :=
    circle_isPLSphere.of_isPLHomeomorphOn
      ((circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_prod_const c).trans
        (S.complement_product.restrict
          (circle_isPLSphere.isPolyhedron.prod (isHPolytope_singleton c).isPolyhedron) hsub))
  obtain ⟨δ, hδ, hδ0, hδ1, -, -⟩ :=
    CircleComplementaryParameter.exists_complementary_parameter hC
      (by norm_num : (-1 : ℝ) < 1) (level_parameter T hc)
      (by rintro x ⟨s, hs, rfl⟩; exact hend s hs)
  exact ⟨⟨δ, hδ, hδ0, hδ1⟩⟩

structure SharedArcs (T : ActualMeridianMarkedCut.Data B) where
  end0 : ArcAt T 0
  lower : ArcAt T S.lowerLevel
  upper : ArcAt T S.upperLevel
  end1 : ArcAt T 1

/-- All four shared actual circle-complement arcs are parameterized
internally, once each, for use by both incident original annuli. -/
theorem exists_shared_arcs (T : ActualMeridianMarkedCut.Data B) : Nonempty (SharedArcs T) := by
  obtain ⟨a0⟩ := exists_arc_at T (by norm_num : (0 : ℝ) ∈ I)
    (fun s hs => (T.second_ends_in_levels hs).1)
  obtain ⟨a1⟩ := exists_arc_at T (by norm_num : (1 : ℝ) ∈ I)
    (fun s hs => (T.second_ends_in_levels hs).2)
  have ha : S.lowerLevel ∈ I := ⟨S.lower_pos.le, (S.levels_lt.trans S.upper_lt_one).le⟩
  have hb : S.upperLevel ∈ I := ⟨(S.lower_pos.trans S.levels_lt).le, S.upper_lt_one.le⟩
  obtain ⟨aa⟩ := exists_arc_at T ha (by
    intro s hs
    have hp : (S.lowerLevel, T.width * s) ∈ Rect := ⟨ha, T.scaled_width_mem hs⟩
    apply S.seam0_trace1.subset
    exact ⟨(B.strips.second_lower _ hp).mpr ⟨S.lower_pos.le, le_rfl⟩,
      (B.strips.second_middle _ hp).mpr ⟨le_rfl, S.levels_lt.le⟩⟩)
  obtain ⟨ab⟩ := exists_arc_at T hb (by
    intro s hs
    have hp : (S.upperLevel, T.width * s) ∈ Rect := ⟨hb, T.scaled_width_mem hs⟩
    apply S.seam1_trace1.subset
    exact ⟨(B.strips.second_upper _ hp).mpr ⟨le_rfl, S.upper_lt_one.le⟩,
      (B.strips.second_middle _ hp).mpr ⟨S.levels_lt.le, le_rfl⟩⟩)
  exact ⟨⟨a0, aa, ab, a1⟩⟩

theorem annulus_end_levels (a b : ℝ) :
    (ActualMeridianBandStrips.annulus S.complementMap a b) '' (Circle ×ˢ {(0 : ℝ)}) =
      S.complementMap '' (Circle ×ˢ {a}) ∧
    (ActualMeridianBandStrips.annulus S.complementMap a b) '' (Circle ×ˢ {(1 : ℝ)}) =
      S.complementMap '' (Circle ×ˢ {b}) := by
  constructor
  · apply Subset.antisymm
    · rintro x ⟨⟨z, u⟩, ⟨hz, hu⟩, hzx⟩
      have hu0 : u = 0 := hu
      subst u
      refine ⟨(z, a), ⟨hz, rfl⟩, ?_⟩
      change S.complementMap (z, ActualMeridianBandStrips.height a b 0) = x at hzx
      rwa [ActualMeridianBandStrips.height_zero] at hzx
    · rintro x ⟨⟨z, u⟩, ⟨hz, hu⟩, hzx⟩
      have hua : u = a := hu
      subst u
      refine ⟨(z, 0), ⟨hz, rfl⟩, ?_⟩
      change S.complementMap (z, ActualMeridianBandStrips.height a b 0) = x
      rw [ActualMeridianBandStrips.height_zero]
      exact hzx
  · apply Subset.antisymm
    · rintro x ⟨⟨z, u⟩, ⟨hz, hu⟩, hzx⟩
      have hu1 : u = 1 := hu
      subst u
      refine ⟨(z, b), ⟨hz, rfl⟩, ?_⟩
      change S.complementMap (z, ActualMeridianBandStrips.height a b 1) = x at hzx
      rwa [ActualMeridianBandStrips.height_one] at hzx
    · rintro x ⟨⟨z, u⟩, ⟨hz, hu⟩, hzx⟩
      have hub : u = b := hu
      subst u
      refine ⟨(z, 1), ⟨hz, rfl⟩, ?_⟩
      change S.complementMap (z, ActualMeridianBandStrips.height a b 1) = x
      rw [ActualMeridianBandStrips.height_one]
      exact hzx

theorem band_end_parameters (T : ActualMeridianMarkedCut.Data B) (a b : ℝ) :
    endArc (bandMap T a b) 0 = endArc T.secondMap a ∧
      endArc (bandMap T a b) 1 = endArc T.secondMap b := by
  constructor
  · exact (show EqOn (fun s => bandMap T a b (0, s))
      (fun s => T.secondMap (a, s)) J from fun _ _ =>
        ActualMeridianBandStrips.strip_zero _ _ _ _ _).image_eq
  · exact (show EqOn (fun s => bandMap T a b (1, s))
      (fun s => T.secondMap (b, s)) J from fun _ _ =>
        ActualMeridianBandStrips.strip_one _ _ _ _ _).image_eq

/-- The literal complementary face of any one of the three actual
bands has a square preserving its two shared arc parameters and
both original cap-side parameters. -/
theorem exists_band_face (T : ActualMeridianMarkedCut.Data B) {a b : ℝ}
    (hmark : (a = 0 ∧ b = S.lowerLevel) ∨
      (a = S.lowerLevel ∧ b = S.upperLevel) ∨ (a = S.upperLevel ∧ b = 1))
    (p : ArcAt T a) (q : ArcAt T b) :
    Nonempty (Face (bandComplement T a b) (bandMap T a b) p.map q.map) := by
  obtain ⟨K, hKfin, W, hKspace, -, hφ, -, hρ, hWK, hproper, h₀, h₁⟩ :=
    ActualMeridianBandStrips.three_actual_bands B T.width_pos T.width_lt_one a b hmark
  letI : Finite K.faces := hKfin.to_subtype
  have hb : IsPLHomeomorphOn p.map I
      (closure (((ActualMeridianBandStrips.annulus S.complementMap a b) ''
        (Circle ×ˢ {(0 : ℝ)})) \ endArc (bandMap T a b) 0)) := by
    rw [(annulus_end_levels (S := S) a b).1, (band_end_parameters T a b).1]
    exact p.product
  have ht : IsPLHomeomorphOn q.map I
      (closure (((ActualMeridianBandStrips.annulus S.complementMap a b) ''
        (Circle ×ˢ {(1 : ℝ)})) \ endArc (bandMap T a b) 1)) := by
    rw [(annulus_end_levels (S := S) a b).2, (band_end_parameters T a b).2]
    exact q.product
  have hp0 : p.map 0 = bandMap T a b (0, -1) :=
    p.minus.trans (ActualMeridianBandStrips.strip_zero _ _ _ _ _).symm
  have hp1 : p.map 1 = bandMap T a b (0, 1) :=
    p.plus.trans (ActualMeridianBandStrips.strip_zero _ _ _ _ _).symm
  have hq0 : q.map 0 = bandMap T a b (1, -1) :=
    q.minus.trans (ActualMeridianBandStrips.strip_one _ _ _ _ _).symm
  have hq1 : q.map 1 = bandMap T a b (1, 1) :=
    q.plus.trans (ActualMeridianBandStrips.strip_one _ _ _ _ _).symm
  obtain ⟨F⟩ := exists_face K hφ hρ hWK hproper
    (fun s hs => (annulus_end_levels (S := S) a b).1.symm.subset (h₀ s hs))
    (fun s hs => (annulus_end_levels (S := S) a b).2.symm.subset (h₁ s hs))
    hb ht hp0 hp1 hq0 hq1
  have he : closure (K.space \ W) = bandComplement T a b := by
    rw [hKspace, ← hρ.image_eq]
    rfl
  exact ⟨he ▸ F⟩

/-- The first original trace uses the same two endpoint-circle
complement parameters as the other three original annuli. -/
theorem exists_first_face (T : ActualMeridianMarkedCut.Data B) (p : ArcAt T 0) (q : ArcAt T 1) :
    Nonempty (Face T.firstComplement T.firstMap p.map q.map) := by
  letI : Finite S.trace0.faces := S.finite_trace0.to_subtype
  have he0 : endArc T.firstMap 0 = endArc T.secondMap 0 :=
    (show EqOn (fun s => T.firstMap (0, s)) (fun s => T.secondMap (0, s)) J from
      fun _ hs => (T.strip_ends hs).1).image_eq
  have he1 : endArc T.firstMap 1 = endArc T.secondMap 1 :=
    (show EqOn (fun s => T.firstMap (1, s)) (fun s => T.secondMap (1, s)) J from
      fun _ hs => (T.strip_ends hs).2).image_eq
  have hp : IsPLHomeomorphOn p.map I
      (closure ((S.trace0Map '' (Circle ×ˢ {(0 : ℝ)})) \ endArc T.firstMap 0)) := by
    rw [← S.complement_lower, he0]
    exact p.product
  have hq : IsPLHomeomorphOn q.map I
      (closure ((S.trace0Map '' (Circle ×ˢ {(1 : ℝ)})) \ endArc T.firstMap 1)) := by
    rw [← S.complement_upper, he1]
    exact q.product
  exact exists_face S.trace0 S.trace0_product T.first_product T.first_subset
    (fun _ hp => T.first_proper hp)
    (fun _ hs => (T.first_ends_in_levels hs).1)
    (fun _ hs => (T.first_ends_in_levels hs).2) hp hq
    (p.minus.trans (T.strip_ends (by norm_num : (-1 : ℝ) ∈ J)).1.symm)
    (p.plus.trans (T.strip_ends (by norm_num : (1 : ℝ) ∈ J)).1.symm)
    (q.minus.trans (T.strip_ends (by norm_num : (-1 : ℝ) ∈ J)).2.symm)
    (q.plus.trans (T.strip_ends (by norm_num : (1 : ℝ) ∈ J)).2.symm)

structure Data (T : ActualMeridianMarkedCut.Data B) where
  arcs : SharedArcs T
  first : Face T.firstComplement T.firstMap arcs.end0.map arcs.end1.map
  lower : Face (bandComplement T 0 S.lowerLevel) (bandMap T 0 S.lowerLevel)
    arcs.end0.map arcs.lower.map
  middle : Face (bandComplement T S.lowerLevel S.upperLevel)
    (bandMap T S.lowerLevel S.upperLevel) arcs.lower.map arcs.upper.map
  upper : Face (bandComplement T S.upperLevel 1) (bandMap T S.upperLevel 1)
    arcs.upper.map arcs.end1.map

/-- All four actual complementary faces, all four common-edge
parameters and their complete marked rectangle charts are outputs. -/
theorem exists_actual_complementary_faces (T : ActualMeridianMarkedCut.Data B) : Nonempty (Data T) := by
  obtain ⟨A⟩ := exists_shared_arcs T
  obtain ⟨F⟩ := exists_first_face T A.end0 A.end1
  obtain ⟨L⟩ := exists_band_face T (Or.inl ⟨rfl, rfl⟩) A.end0 A.lower
  obtain ⟨M⟩ := exists_band_face T (Or.inr (Or.inl ⟨rfl, rfl⟩)) A.lower A.upper
  obtain ⟨R⟩ := exists_band_face T (Or.inr (Or.inr ⟨rfl, rfl⟩)) A.upper A.end1
  exact ⟨⟨A, F, L, M, R⟩⟩

end RauzyN4.ActualMeridianComplementFaces

import RauzyN4.ActualMeridianComplementFaces

/-!
Actual incidences of the three complementary marked band faces.
Their union is the literal whole second complementary face, their
adjacent intersections are the prescribed shared complementary arcs,
and the first and last faces are disjoint.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.AnnularStripComplement

namespace RauzyN4.ActualMeridianComplementFaces

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {D : ActualAnnularMeridian.Data S}
  {B : ActualMeridianBicollar.Data D}

private theorem band_bounds {a b : ℝ}
    (hmark : (a = 0 ∧ b = S.lowerLevel) ∨
      (a = S.lowerLevel ∧ b = S.upperLevel) ∨ (a = S.upperLevel ∧ b = 1)) :
    0 ≤ a ∧ a < b ∧ b ≤ 1 := by
  rcases hmark with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨le_rfl, S.lower_pos, (S.levels_lt.trans S.upper_lt_one).le⟩
  · exact ⟨S.lower_pos.le, S.levels_lt, S.upper_lt_one.le⟩
  · exact ⟨(S.lower_pos.trans S.levels_lt).le, S.upper_lt_one, le_rfl⟩

theorem bandStrip_eq_image (T : ActualMeridianMarkedCut.Data B) {a b : ℝ} (hab : a < b) :
    bandStrip T a b = T.secondMap '' (Icc a b ×ˢ J) := by
  have ht : IsPLHomeomorphOn (ActualMeridianBandStrips.height a b) I (Icc a b) :=
    isPLHomeomorphOn_mul_add_Icc (m := b - a) (c := a)
      (a := 0) (b := 1) (a' := a) (b' := b) (sub_pos.mpr hab) (by ring) (by ring)
  have hh : IsPLHomeomorphOn (Prod.map (ActualMeridianBandStrips.height a b) id)
      Rect (Icc a b ×ˢ J) :=
    ht.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  have he : bandMap T a b = T.secondMap ∘ Prod.map (ActualMeridianBandStrips.height a b) id := rfl
  rw [bandStrip, he, image_comp, hh.image_eq]

private theorem second_mem_band (T : ActualMeridianMarkedCut.Data B) {a b : ℝ}
    (hmark : (a = 0 ∧ b = S.lowerLevel) ∨
      (a = S.lowerLevel ∧ b = S.upperLevel) ∨ (a = S.upperLevel ∧ b = 1))
    {p : ℝ × ℝ} (hp : p ∈ Rect) :
    T.secondMap p ∈ band (S := S) a b ↔ p.1 ∈ Icc a b := by
  have hp' : (p.1, T.width * p.2) ∈ Rect := ⟨hp.1, T.scaled_width_mem hp.2⟩
  rcases hmark with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact B.strips.second_lower _ hp'
  · change T.secondMap p ∈ S.complementMap '' (Circle ×ˢ Icc S.lowerLevel S.upperLevel) ↔ _
    rw [← S.trace1_band]
    exact B.strips.second_middle _ hp'
  · exact B.strips.second_upper _ hp'

/-- The removed strip on each actual band is its literal trace from
the one uniformly narrowed second strip. -/
theorem band_strip_trace (T : ActualMeridianMarkedCut.Data B) {a b : ℝ}
    (hmark : (a = 0 ∧ b = S.lowerLevel) ∨
      (a = S.lowerLevel ∧ b = S.upperLevel) ∨ (a = S.upperLevel ∧ b = 1)) :
    band (S := S) a b ∩ T.secondStrip = bandStrip T a b := by
  obtain ⟨ha, hab, hb⟩ := band_bounds hmark
  rw [bandStrip_eq_image T hab]
  apply Subset.antisymm
  · rintro x ⟨hxBand, ⟨p, hp, hpx⟩⟩
    have hpab := (second_mem_band T hmark hp).mp (hpx.symm ▸ hxBand)
    exact ⟨p, ⟨hpab, hp.2⟩, hpx⟩
  · rintro x ⟨p, hp, rfl⟩
    have hpR : p ∈ Rect := ⟨⟨ha.trans hp.1.1, hp.1.2.trans hb⟩, hp.2⟩
    exact ⟨(second_mem_band T hmark hpR).mpr hp.1, ⟨p, hpR, rfl⟩⟩

theorem band_complement_subset (T : ActualMeridianMarkedCut.Data B) {a b : ℝ}
    (hmark : (a = 0 ∧ b = S.lowerLevel) ∨
      (a = S.lowerLevel ∧ b = S.upperLevel) ∨ (a = S.upperLevel ∧ b = 1)) :
    bandComplement T a b ⊆ band (S := S) a b := by
  obtain ⟨K, hKfin, W, hKspace, -, -, -, -, -, -, -, -⟩ :=
    ActualMeridianBandStrips.three_actual_bands B T.width_pos T.width_lt_one a b hmark
  letI : Finite K.faces := hKfin.to_subtype
  change K.space = band (S := S) a b at hKspace
  have hclosed : IsClosed (band (S := S) a b) := hKspace ▸ (isPolyhedron_space K).isClosed
  exact closure_minimal sdiff_subset hclosed

/-- The two old level-circle traces of each complementary band face
are the same globally chosen literal complementary circle arcs. -/
theorem band_complement_traces (T : ActualMeridianMarkedCut.Data B) {a b : ℝ}
    (hmark : (a = 0 ∧ b = S.lowerLevel) ∨
      (a = S.lowerLevel ∧ b = S.upperLevel) ∨ (a = S.upperLevel ∧ b = 1)) :
    bandComplement T a b ∩ (S.complementMap '' (Circle ×ˢ {a})) = T.levelComplement a ∧
    bandComplement T a b ∩ (S.complementMap '' (Circle ×ˢ {b})) = T.levelComplement b := by
  obtain ⟨K, hKfin, W, hKspace, -, hφ, -, hρ, hWK, hproper, h₀, h₁⟩ :=
    ActualMeridianBandStrips.three_actual_bands B T.width_pos T.width_lt_one a b hmark
  letI : Finite K.faces := hKfin.to_subtype
  have h := AnnularStripIncidence.complement_boundary_traces K hφ hρ hWK hproper
    (fun s hs => (annulus_end_levels (S := S) a b).1.symm.subset (h₀ s hs))
    (fun s hs => (annulus_end_levels (S := S) a b).2.symm.subset (h₁ s hs))
  have hend := band_end_parameters T a b
  dsimp only [bandMap] at hend
  dsimp only [AnnularStripIncidence.level] at h
  rw [(annulus_end_levels (S := S) a b).1, (annulus_end_levels (S := S) a b).2,
    hend.1, hend.2, hKspace, ← hρ.image_eq] at h
  exact h

private theorem adjacent_bands_inter {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    band (S := S) a b ∩ band (S := S) b c = S.complementMap '' (Circle ×ˢ {b}) := by
  have h0 : Circle ×ˢ Icc a b ⊆ Cylinder :=
    fun p hp => ⟨hp.1, ha.trans hp.2.1, hp.2.2.trans (hbc.trans hc)⟩
  have h1 : Circle ×ˢ Icc b c ⊆ Cylinder :=
    fun p hp => ⟨hp.1, (ha.trans hab).trans hp.2.1, hp.2.2.trans hc⟩
  change (S.complementMap '' (Circle ×ˢ Icc a b)) ∩
    (S.complementMap '' (Circle ×ˢ Icc b c)) = _
  rw [← S.complement_product.bijOn.injOn.image_inter h0 h1]
  have he : (Circle ×ˢ Icc a b) ∩ (Circle ×ˢ Icc b c) = Circle ×ˢ {b} := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1.1, le_antisymm hp.1.2.2 hp.2.2.1⟩
    · intro hp
      have ht : p.2 = b := hp.2
      exact ⟨⟨hp.1, ht.symm ▸ ⟨hab, le_rfl⟩⟩, hp.1, ht.symm ▸ ⟨le_rfl, hbc⟩⟩
  rw [he]

private theorem outside_bands_disjoint :
    Disjoint (band (S := S) 0 S.lowerLevel) (band (S := S) S.upperLevel 1) := by
  apply disjoint_left.mpr
  rintro x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
  have hpI : p ∈ Cylinder :=
    ⟨hp.1, hp.2.1, hp.2.2.trans (S.levels_lt.trans S.upper_lt_one).le⟩
  have hqI : q ∈ Cylinder :=
    ⟨hq.1, (S.lower_pos.trans S.levels_lt).le.trans hq.2.1, hq.2.2⟩
  have he := congrArg Prod.snd (S.complement_product.bijOn.injOn hpI hqI (hpx.trans hqx.symm))
  linarith [hp.2.2, hq.2.1, S.levels_lt]

private theorem three_bands_cover :
    (band (S := S) 0 S.lowerLevel ∪ band (S := S) S.lowerLevel S.upperLevel) ∪
      band (S := S) S.upperLevel 1 = S.complement.space := by
  change ((S.complementMap '' (Circle ×ˢ Icc (0 : ℝ) S.lowerLevel)) ∪
    (S.complementMap '' (Circle ×ˢ Icc S.lowerLevel S.upperLevel))) ∪
    (S.complementMap '' (Circle ×ˢ Icc S.upperLevel (1 : ℝ))) = _
  rw [← image_union, ← prod_union, Icc_union_Icc_eq_Icc S.lower_pos.le S.levels_lt.le,
    ← image_union, ← prod_union,
    Icc_union_Icc_eq_Icc (S.lower_pos.trans S.levels_lt).le S.upper_lt_one.le]
  exact S.complement_product.image_eq

/-- Complete actual incidence data for the three marked face disks.
Nothing here assumes that the face charts have compatible images. -/
theorem actual_band_complement_incidence (T : ActualMeridianMarkedCut.Data B) :
    ((bandComplement T 0 S.lowerLevel ∪ bandComplement T S.lowerLevel S.upperLevel) ∪
      bandComplement T S.upperLevel 1 = T.secondComplement) ∧
    (bandComplement T 0 S.lowerLevel ∩ bandComplement T S.lowerLevel S.upperLevel =
      T.levelComplement S.lowerLevel) ∧
    (bandComplement T S.lowerLevel S.upperLevel ∩ bandComplement T S.upperLevel 1 =
      T.levelComplement S.upperLevel) ∧
    Disjoint (bandComplement T 0 S.lowerLevel) (bandComplement T S.upperLevel 1) := by
  have hm0 : ((0 : ℝ) = 0 ∧ S.lowerLevel = S.lowerLevel) ∨
      (0 = S.lowerLevel ∧ S.lowerLevel = S.upperLevel) ∨
      (0 = S.upperLevel ∧ S.lowerLevel = 1) := Or.inl ⟨rfl, rfl⟩
  have hm1 : (S.lowerLevel = 0 ∧ S.upperLevel = S.lowerLevel) ∨
      (S.lowerLevel = S.lowerLevel ∧ S.upperLevel = S.upperLevel) ∨
      (S.lowerLevel = S.upperLevel ∧ S.upperLevel = 1) := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hm2 : (S.upperLevel = 0 ∧ (1 : ℝ) = S.lowerLevel) ∨
      (S.upperLevel = S.lowerLevel ∧ (1 : ℝ) = S.upperLevel) ∨
      (S.upperLevel = S.upperLevel ∧ (1 : ℝ) = 1) := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hdiff {a b : ℝ}
      (hm : (a = 0 ∧ b = S.lowerLevel) ∨
        (a = S.lowerLevel ∧ b = S.upperLevel) ∨ (a = S.upperLevel ∧ b = 1)) :
      band (S := S) a b \ T.secondStrip = band (S := S) a b \ bandStrip T a b := by
    rw [← band_strip_trace T hm]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    change closure (S.complement.space \ T.secondStrip) = _
    rw [← three_bands_cover (S := S), union_sdiff_distrib, union_sdiff_distrib,
      closure_union, closure_union, hdiff hm0, hdiff hm1, hdiff hm2]
    rfl
  · exact AnnularStripIncidence.intersection_of_common_trace
      (band_complement_subset T hm0) (band_complement_subset T hm1)
      (adjacent_bands_inter le_rfl S.lower_pos.le S.levels_lt.le S.upper_lt_one.le)
      (band_complement_traces T hm0).2 (band_complement_traces T hm1).1
  · exact AnnularStripIncidence.intersection_of_common_trace
      (band_complement_subset T hm1) (band_complement_subset T hm2)
      (adjacent_bands_inter S.lower_pos.le S.levels_lt.le S.upper_lt_one.le le_rfl)
      (band_complement_traces T hm1).2 (band_complement_traces T hm2).1
  · exact outside_bands_disjoint.mono
      (band_complement_subset T hm0) (band_complement_subset T hm2)

end RauzyN4.ActualMeridianComplementFaces

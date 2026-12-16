import RauzyN4.ActualMeridianBandIncidence
import RauzyN4.ThreeBandRectangle

/-!
The three actual complementary band disks are glued into one actual
rectangle on the whole second complementary face.  The original
three face maps, both internal levels and both cap-side curves are
preserved pointwise.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMeridianComplementFaces

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev WideRect : Set (ℝ × ℝ) := J ×ˢ I

namespace Face

variable {P : Set E} {ρ : ℝ × ℝ → E} {b t : ℝ → E}

def normalized (F : Face P ρ b t) : ℝ × ℝ → E := fun p => F.map (p.1, 2 * p.2 - 1)

theorem normalized_product (F : Face P ρ b t) :
    IsPLHomeomorphOn F.normalized WideRect P := by
  have ht : IsPLHomeomorphOn (fun u : ℝ => 2 * u - 1) I J := by
    simpa only [sub_eq_add_neg] using isPLHomeomorphOn_mul_add_Icc
      (m := 2) (c := -1) (a := 0) (b := 1) (a' := -1) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) J J :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  exact (hid.prodMap ht).trans F.product

theorem normalized_minus (F : Face P ρ b t) {u : ℝ} (hu : u ∈ I) :
    F.normalized (-1, u) = ρ (u, -1) := F.minus u hu

theorem normalized_plus (F : Face P ρ b t) {u : ℝ} (hu : u ∈ I) :
    F.normalized (1, u) = ρ (u, 1) := F.plus u hu

theorem normalized_lower (F : Face P ρ b t) {s : ℝ} (hs : s ∈ J) :
    F.normalized (s, 0) = b ((s + 1) / 2) := by
  have hu : (s + 1) / 2 ∈ I := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hh := F.lower ((s + 1) / 2) hu
  rw [show 2 * ((s + 1) / 2) - 1 = s by ring] at hh
  change F.map (s, 2 * 0 - 1) = _
  rw [show (2 : ℝ) * 0 - 1 = -1 by norm_num]
  exact hh

theorem normalized_upper (F : Face P ρ b t) {s : ℝ} (hs : s ∈ J) :
    F.normalized (s, 1) = t ((s + 1) / 2) := by
  have hu : (s + 1) / 2 ∈ I := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hh := F.upper ((s + 1) / 2) hu
  rw [show 2 * ((s + 1) / 2) - 1 = s by ring] at hh
  change F.map (s, 2 * 1 - 1) = _
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]
  exact hh

private theorem half_interval :
    IsPLHomeomorphOn (fun s : ℝ => (s + 1) / 2) J I := by
  have h := isPLHomeomorphOn_mul_add_Icc (m := (1 / 2 : ℝ)) (c := (1 / 2 : ℝ))
    (a := -1) (b := 1) (a' := 0) (b' := 1)
    (by norm_num) (by norm_num) (by norm_num)
  exact h.congr (fun s _ => by change (s + 1) / 2 = (1 / 2 : ℝ) * s + 1 / 2; ring)

theorem normalized_edge_lower (F : Face P ρ b t) {A : Set E}
    (hb : IsPLHomeomorphOn b I A) : ThreeBandRectangle.edge F.normalized 0 = A := by
  have he : EqOn (fun s => F.normalized (s, 0)) (b ∘ fun s => (s + 1) / 2) J :=
    fun _ hs => F.normalized_lower hs
  change (fun s => F.normalized (s, 0)) '' J = A
  rw [he.image_eq, image_comp, half_interval.image_eq, hb.image_eq]

theorem normalized_edge_upper (F : Face P ρ b t) {A : Set E}
    (ht : IsPLHomeomorphOn t I A) : ThreeBandRectangle.edge F.normalized 1 = A := by
  have he : EqOn (fun s => F.normalized (s, 1)) (t ∘ fun s => (s + 1) / 2) J :=
    fun _ hs => F.normalized_upper hs
  change (fun s => F.normalized (s, 1)) '' J = A
  rw [he.image_eq, image_comp, half_interval.image_eq, ht.image_eq]

end Face

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C} {D : ActualAnnularMeridian.Data S}
  {B : ActualMeridianBicollar.Data D}

structure WallRectangle (T : ActualMeridianMarkedCut.Data B) where
  faces : Data T
  map : ℝ × ℝ → E
  product : IsPLHomeomorphOn map WideRect T.secondComplement
  lower_band : ∀ s ∈ J, ∀ u ∈ I,
    map (s, S.lowerLevel * u) = faces.lower.normalized (s, u)
  middle_band : ∀ s ∈ J, ∀ u ∈ I,
    map (s, S.lowerLevel + (S.upperLevel - S.lowerLevel) * u) =
      faces.middle.normalized (s, u)
  upper_band : ∀ s ∈ J, ∀ u ∈ I,
    map (s, S.upperLevel + (1 - S.upperLevel) * u) = faces.upper.normalized (s, u)
  end0 : ∀ s ∈ J, map (s, 0) = faces.first.normalized (s, 0)
  end1 : ∀ s ∈ J, map (s, 1) = faces.first.normalized (s, 1)
  minus : ∀ u ∈ I, map (-1, u) = T.secondMap (u, -1)
  plus : ∀ u ∈ I, map (1, u) = T.secondMap (u, 1)

/-- The complete second wall rectangle, including all three old
face markings and its two actual cap-side curves, is constructed
from the one actual cut. -/
theorem exists_actual_wall_rectangle (T : ActualMeridianMarkedCut.Data B) :
    Nonempty (WallRectangle T) := by
  obtain ⟨F⟩ := exists_actual_complementary_faces T
  obtain ⟨hcover, hmeet0, hmeet1, hdis⟩ := actual_band_complement_incidence T
  have hjoin0 (s : ℝ) (hs : s ∈ J) :
      F.lower.normalized (s, 1) = F.middle.normalized (s, 0) :=
    (F.lower.normalized_upper hs).trans (F.middle.normalized_lower hs).symm
  have hjoin1 (s : ℝ) (hs : s ∈ J) :
      F.middle.normalized (s, 1) = F.upper.normalized (s, 0) :=
    (F.middle.normalized_upper hs).trans (F.upper.normalized_lower hs).symm
  have hmeet0' : bandComplement T 0 S.lowerLevel ∩
      bandComplement T S.lowerLevel S.upperLevel = ThreeBandRectangle.edge F.lower.normalized 1 :=
    hmeet0.trans (F.lower.normalized_edge_upper F.arcs.lower.product).symm
  have hmeet1' : bandComplement T S.lowerLevel S.upperLevel ∩
      bandComplement T S.upperLevel 1 = ThreeBandRectangle.edge F.middle.normalized 1 :=
    hmeet1.trans (F.middle.normalized_edge_upper F.arcs.upper.product).symm
  obtain ⟨H, hH, hH0, hHm, hH1⟩ := ThreeBandRectangle.exists_three_marked_bands
    F.lower.normalized_product F.middle.normalized_product F.upper.normalized_product
    hjoin0 hjoin1 hmeet0' hmeet1' hdis S.lower_pos S.levels_lt S.upper_lt_one
  rw [hcover] at hH
  have h0 (s : ℝ) (hs : s ∈ J) : H (s, 0) = F.first.normalized (s, 0) := by
    have hh := hH0 s hs 0 (by norm_num)
    rw [mul_zero] at hh
    exact hh.trans ((F.lower.normalized_lower hs).trans (F.first.normalized_lower hs).symm)
  have h1 (s : ℝ) (hs : s ∈ J) : H (s, 1) = F.first.normalized (s, 1) := by
    have hh := hH1 s hs 1 (by norm_num)
    rw [show S.upperLevel + (1 - S.upperLevel) * 1 = (1 : ℝ) by ring] at hh
    exact hh.trans ((F.upper.normalized_upper hs).trans (F.first.normalized_upper hs).symm)
  have hside (ε : ℝ) (hε : ε = -1 ∨ ε = 1) (u : ℝ) (hu : u ∈ I) :
      H (ε, u) = T.secondMap (u, ε) := by
    have hεJ : ε ∈ J := by rcases hε with rfl | rfl <;> norm_num
    have hl (v : ℝ) (hv : v ∈ I) :
        F.lower.normalized (ε, v) = bandMap T 0 S.lowerLevel (v, ε) := by
      rcases hε with rfl | rfl
      · exact F.lower.normalized_minus hv
      · exact F.lower.normalized_plus hv
    have hm (v : ℝ) (hv : v ∈ I) :
        F.middle.normalized (ε, v) = bandMap T S.lowerLevel S.upperLevel (v, ε) := by
      rcases hε with rfl | rfl
      · exact F.middle.normalized_minus hv
      · exact F.middle.normalized_plus hv
    have hr (v : ℝ) (hv : v ∈ I) :
        F.upper.normalized (ε, v) = bandMap T S.upperLevel 1 (v, ε) := by
      rcases hε with rfl | rfl
      · exact F.upper.normalized_minus hv
      · exact F.upper.normalized_plus hv
    by_cases hua : u ≤ S.lowerLevel
    · let v := u / S.lowerLevel
      have hv : v ∈ I :=
        ⟨div_nonneg hu.1 S.lower_pos.le, (div_le_one S.lower_pos).mpr hua⟩
      have he : S.lowerLevel * v = u := by dsimp only [v]; field_simp [S.lower_pos.ne']
      rw [← he, hH0 ε hεJ v hv, hl v hv]
      change B.strips.second (ActualMeridianBandStrips.height 0 S.lowerLevel v,
        T.width * ε) = T.secondMap (S.lowerLevel * v, ε)
      rw [show ActualMeridianBandStrips.height 0 S.lowerLevel v = S.lowerLevel * v by
        dsimp [ActualMeridianBandStrips.height]; ring]
    · have hau : S.lowerLevel ≤ u := (lt_of_not_ge hua).le
      by_cases hub : u ≤ S.upperLevel
      · let v := (u - S.lowerLevel) / (S.upperLevel - S.lowerLevel)
        have hp : 0 < S.upperLevel - S.lowerLevel := sub_pos.mpr S.levels_lt
        have hv : v ∈ I := by
          constructor
          · exact div_nonneg (sub_nonneg.mpr hau) hp.le
          · apply (div_le_one hp).mpr
            linarith
        have he : S.lowerLevel + (S.upperLevel - S.lowerLevel) * v = u := by
          dsimp only [v]
          field_simp [hp.ne'] <;> ring
        rw [← he, hHm ε hεJ v hv, hm v hv]
        change B.strips.second (ActualMeridianBandStrips.height S.lowerLevel S.upperLevel v,
          T.width * ε) = T.secondMap (S.lowerLevel + (S.upperLevel - S.lowerLevel) * v, ε)
        rw [show ActualMeridianBandStrips.height S.lowerLevel S.upperLevel v =
          S.lowerLevel + (S.upperLevel - S.lowerLevel) * v by
            dsimp [ActualMeridianBandStrips.height]; ring]
      · have hbu : S.upperLevel ≤ u := (lt_of_not_ge hub).le
        let v := (u - S.upperLevel) / (1 - S.upperLevel)
        have hp : 0 < 1 - S.upperLevel := sub_pos.mpr S.upper_lt_one
        have hv : v ∈ I := by
          constructor
          · exact div_nonneg (sub_nonneg.mpr hbu) hp.le
          · apply (div_le_one hp).mpr
            linarith [hu.2]
        have he : S.upperLevel + (1 - S.upperLevel) * v = u := by
          dsimp only [v]
          field_simp [hp.ne'] <;> ring
        rw [← he, hH1 ε hεJ v hv, hr v hv]
        change B.strips.second (ActualMeridianBandStrips.height S.upperLevel 1 v,
          T.width * ε) = T.secondMap (S.upperLevel + (1 - S.upperLevel) * v, ε)
        rw [show ActualMeridianBandStrips.height S.upperLevel 1 v =
          S.upperLevel + (1 - S.upperLevel) * v by
            dsimp [ActualMeridianBandStrips.height]; ring]
  exact ⟨{
    faces := F
    map := H
    product := hH
    lower_band := hH0
    middle_band := hHm
    upper_band := hH1
    end0 := h0
    end1 := h1
    minus := fun u hu => hside (-1) (Or.inl rfl) u hu
    plus := fun u hu => hside 1 (Or.inr rfl) u hu }⟩

end RauzyN4.ActualMeridianComplementFaces

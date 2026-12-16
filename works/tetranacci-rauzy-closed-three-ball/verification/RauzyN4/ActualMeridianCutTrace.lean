import RauzyN4.ActualMeridianMarkedCut
import RauzyN4.ActualMeridianBandStrips
import RauzyN4.AnnularStripIncidence

/-!
The actual marked meridian cut has exactly the two prescribed strip
traces on the two large boundary annuli.  Their closed complements
cover the entire complementary wall and meet in exactly the two
shared complementary circle arcs.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.AnnularStripComplement

namespace RauzyN4.ActualMeridianMarkedCut.Data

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

abbrev firstMap (T : Data B) : ℝ × ℝ → E := fun p => B.first (p.1, T.width * p.2)
abbrev secondMap (T : Data B) : ℝ × ℝ → E := fun p => B.strips.second (p.1, T.width * p.2)
def firstStrip (T : Data B) : Set E := T.firstMap '' Rect
def secondStrip (T : Data B) : Set E := T.secondMap '' Rect
def firstComplement (T : Data B) : Set E := closure (S.trace0.space \ T.firstStrip)
def secondComplement (T : Data B) : Set E := closure (S.complement.space \ T.secondStrip)
def levelComplement (T : Data B) (c : ℝ) : Set E :=
  closure ((S.complementMap '' (Circle ×ˢ {c})) \ endArc T.secondMap c)

theorem first_subset (T : Data B) : T.firstStrip ⊆ S.trace0.space := by
  rintro x ⟨p, hp, rfl⟩
  exact B.strips.first_in_trace (B.first_homeomorph.bijOn.mapsTo
    ⟨hp.1, T.scaled_width_mem hp.2⟩)

theorem second_subset (T : Data B) : T.secondStrip ⊆ S.complement.space := by
  rintro x ⟨p, hp, rfl⟩
  exact B.strips.second_in_complement (B.strips.second_homeomorph.bijOn.mapsTo
    ⟨hp.1, T.scaled_width_mem hp.2⟩)

theorem strip_ends (T : Data B) {s : ℝ} (hs : s ∈ J) :
    T.firstMap (0, s) = T.secondMap (0, s) ∧
      T.firstMap (1, s) = T.secondMap (1, s) :=
  ⟨B.first_end0 _ (T.scaled_width_mem hs), B.first_end1 _ (T.scaled_width_mem hs)⟩

theorem first_product (T : Data B) : IsPLHomeomorphOn T.firstMap Rect T.firstStrip := by
  obtain ⟨W, hW, -, -, -, -, -⟩ :=
    ActualMeridianBandStrips.first_actual_band B T.width_pos T.width_lt_one
  have he : EqOn T.firstMap (ActualMeridianBandStrips.strip B.first 0 1 T.width) Rect := by
    intro p _
    change B.first (p.1, T.width * p.2) =
      B.first (ActualMeridianBandStrips.height 0 1 p.1, T.width * p.2)
    rw [show ActualMeridianBandStrips.height 0 1 p.1 = p.1 by
      dsimp [ActualMeridianBandStrips.height]; ring]
  have h := hW.congr he
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    h.isPiecewiseAffineOn h.bijOn.injOn.bijOn_image

theorem second_product (T : Data B) : IsPLHomeomorphOn T.secondMap Rect T.secondStrip := by
  have hw : IsPLHomeomorphOn (fun s : ℝ => T.width * s) J (Icc (-T.width) T.width) := by
    have h := isPLHomeomorphOn_mul_add_Icc (m := T.width) (c := 0)
      (a := -1) (b := 1) (a' := -T.width) (b' := T.width)
      T.width_pos (by ring) (by ring)
    exact h.congr (fun s _ => by change T.width * s = T.width * s + 0; rw [add_zero])
  have hsub : I ×ˢ Icc (-T.width) T.width ⊆ Rect := by
    intro p hp
    exact ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2, T.width_lt_one]⟩
  have h := (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.prodMap hw).trans
    (B.strips.second_homeomorph.restrict
      (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    h.isPiecewiseAffineOn h.bijOn.injOn.bijOn_image

theorem first_proper (T : Data B) {p : ℝ × ℝ} (hp : p ∈ Rect) :
    T.firstMap p ∈ (boundaryComplex 2 S.trace0).space ↔ p.1 = 0 ∨ p.1 = 1 :=
  B.first_proper _ ⟨hp.1, T.scaled_width_mem hp.2⟩

private theorem trace0_boundary :
    (boundaryComplex 2 S.trace0).space = S.trace0.space ∩ S.complement.space := by
  letI : Finite S.trace0.faces := S.finite_trace0.to_subtype
  have hb := (PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus
    S.trace0 S.trace0_product).2
  rw [S.complement_meet, S.complement_lower, S.complement_upper,
    ← image_union, ← prod_union, singleton_union]
  exact hb

private theorem complement_boundary :
    (boundaryComplex 2 S.complement).space = S.trace0.space ∩ S.complement.space := by
  letI : Finite S.complement.faces := S.finite_complement.to_subtype
  have hb := (PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus
    S.complement S.complement_product).2
  rw [S.complement_meet, ← image_union, ← prod_union, singleton_union]
  exact hb

theorem second_proper (T : Data B) {p : ℝ × ℝ} (hp : p ∈ Rect) :
    T.secondMap p ∈ (boundaryComplex 2 S.complement).space ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [complement_boundary, mem_inter_iff]
  have hc : T.secondMap p ∈ S.complement.space := T.second_subset ⟨p, hp, rfl⟩
  rw [and_iff_left hc]
  exact B.strips.second_trace0 _ ⟨hp.1, T.scaled_width_mem hp.2⟩

theorem second_ends_in_levels (T : Data B) {s : ℝ} (hs : s ∈ J) :
    T.secondMap (0, s) ∈ S.complementMap '' (Circle ×ˢ {(0 : ℝ)}) ∧
      T.secondMap (1, s) ∈ S.complementMap '' (Circle ×ˢ {(1 : ℝ)}) := by
  have h0 : (0, T.width * s) ∈ Rect := ⟨by norm_num, T.scaled_width_mem hs⟩
  have h1 : (1, T.width * s) ∈ Rect := ⟨by norm_num, T.scaled_width_mem hs⟩
  constructor
  · apply S.seam0_trace0.subset
    exact ⟨(B.strips.second_lower _ h0).mpr ⟨le_rfl, S.lower_pos.le⟩,
      (B.strips.second_trace0 _ h0).mpr (Or.inl rfl)⟩
  · apply S.seam1_trace0.subset
    exact ⟨(B.strips.second_upper _ h1).mpr ⟨S.upper_lt_one.le, le_rfl⟩,
      (B.strips.second_trace0 _ h1).mpr (Or.inr rfl)⟩

theorem first_ends_in_levels (T : Data B) {s : ℝ} (hs : s ∈ J) :
    T.firstMap (0, s) ∈ S.trace0Map '' (Circle ×ˢ {(0 : ℝ)}) ∧
      T.firstMap (1, s) ∈ S.trace0Map '' (Circle ×ˢ {(1 : ℝ)}) := by
  rw [(T.strip_ends hs).1, (T.strip_ends hs).2]
  exact ⟨S.complement_lower.subset (T.second_ends_in_levels hs).1,
    S.complement_upper.subset (T.second_ends_in_levels hs).2⟩

theorem wall_inter_trace0 (T : Data B) : T.cut.wall ∩ S.trace0.space = T.firstStrip := by
  apply Subset.antisymm
  · rintro x ⟨hxW, hxK⟩
    rcases T.wall_union.subset hxW with hx | ⟨p, hp, hpx⟩
    · exact hx
    · change T.secondMap p = x at hpx
      have hx0 : T.secondMap p ∈ S.trace0.space := hpx.symm ▸ hxK
      rcases (B.strips.second_trace0 (p.1, T.width * p.2)
        ⟨hp.1, T.scaled_width_mem hp.2⟩).mp hx0 with h | h
      · have he : p.1 = 0 := h
        refine ⟨(0, p.2), ⟨by norm_num, hp.2⟩, ?_⟩
        exact (T.strip_ends hp.2).1.trans
          ((congrArg T.secondMap (show p = (0, p.2) from Prod.ext he rfl)).symm.trans hpx)
      · have he : p.1 = 1 := h
        refine ⟨(1, p.2), ⟨by norm_num, hp.2⟩, ?_⟩
        exact (T.strip_ends hp.2).2.trans
          ((congrArg T.secondMap (show p = (1, p.2) from Prod.ext he rfl)).symm.trans hpx)
  · intro x hx
    exact ⟨T.wall_union.symm.subset (Or.inl hx), T.first_subset hx⟩

theorem wall_inter_complement (T : Data B) : T.cut.wall ∩ S.complement.space = T.secondStrip := by
  apply Subset.antisymm
  · rintro x ⟨hxW, hxK⟩
    rcases T.wall_union.subset hxW with ⟨p, hp, hpx⟩ | hx
    · change T.firstMap p = x at hpx
      have hx0 : T.firstMap p ∈ (boundaryComplex 2 S.trace0).space :=
        trace0_boundary.symm.subset
          ⟨T.first_subset ⟨p, hp, rfl⟩, hpx.symm ▸ hxK⟩
      rcases (T.first_proper hp).mp hx0 with he | he
      · refine ⟨(0, p.2), ⟨by norm_num, hp.2⟩, ?_⟩
        exact (T.strip_ends hp.2).1.symm.trans
          ((congrArg T.firstMap (show p = (0, p.2) from Prod.ext he rfl)).symm.trans hpx)
      · refine ⟨(1, p.2), ⟨by norm_num, hp.2⟩, ?_⟩
        exact (T.strip_ends hp.2).2.symm.trans
          ((congrArg T.firstMap (show p = (1, p.2) from Prod.ext he rfl)).symm.trans hpx)
    · exact hx
  · intro x hx
    exact ⟨T.wall_union.symm.subset (Or.inr hx), T.second_subset hx⟩

theorem complementary_wall_cover (T : Data B) :
    closure ((boundaryComplex 3 C.neighborhood).space \ T.cut.wall) =
      T.firstComplement ∪ T.secondComplement := by
  rw [← S.complement_cover]
  exact AnnularStripIncidence.closure_complement_union
    ((inter_comm _ _).trans T.wall_inter_trace0)
    ((inter_comm _ _).trans T.wall_inter_complement)

theorem first_complement_traces (T : Data B) :
    T.firstComplement ∩ (S.complementMap '' (Circle ×ˢ {(0 : ℝ)})) = T.levelComplement 0 ∧
    T.firstComplement ∩ (S.complementMap '' (Circle ×ˢ {(1 : ℝ)})) = T.levelComplement 1 := by
  letI : Finite S.trace0.faces := S.finite_trace0.to_subtype
  have h := AnnularStripIncidence.complement_boundary_traces S.trace0 S.trace0_product
    T.first_product T.first_subset (fun p hp => T.first_proper hp)
    (fun s hs => (T.first_ends_in_levels hs).1)
    (fun s hs => (T.first_ends_in_levels hs).2)
  have he0 : endArc T.firstMap 0 = endArc T.secondMap 0 :=
    (show EqOn (fun s => T.firstMap (0, s)) (fun s => T.secondMap (0, s)) J from
      fun _ hs => (T.strip_ends hs).1).image_eq
  have he1 : endArc T.firstMap 1 = endArc T.secondMap 1 :=
    (show EqOn (fun s => T.firstMap (1, s)) (fun s => T.secondMap (1, s)) J from
      fun _ hs => (T.strip_ends hs).2).image_eq
  dsimp only [AnnularStripIncidence.level] at h
  rw [← S.complement_lower, ← S.complement_upper, he0, he1] at h
  exact h

theorem second_complement_traces (T : Data B) :
    T.secondComplement ∩ (S.complementMap '' (Circle ×ˢ {(0 : ℝ)})) = T.levelComplement 0 ∧
    T.secondComplement ∩ (S.complementMap '' (Circle ×ˢ {(1 : ℝ)})) = T.levelComplement 1 := by
  letI : Finite S.complement.faces := S.finite_complement.to_subtype
  exact AnnularStripIncidence.complement_boundary_traces S.complement S.complement_product
    T.second_product T.second_subset (fun p hp => T.second_proper hp)
    (fun s hs => (T.second_ends_in_levels hs).1)
    (fun s hs => (T.second_ends_in_levels hs).2)

theorem complementary_faces_meet (T : Data B) :
    T.firstComplement ∩ T.secondComplement = T.levelComplement 0 ∪ T.levelComplement 1 := by
  letI : Finite S.trace0.faces := S.finite_trace0.to_subtype
  letI : Finite S.complement.faces := S.finite_complement.to_subtype
  have h0 : T.firstComplement ⊆ S.trace0.space :=
    closure_minimal sdiff_subset (isPolyhedron_space S.trace0).isClosed
  have h1 : T.secondComplement ⊆ S.complement.space :=
    closure_minimal sdiff_subset (isPolyhedron_space S.complement).isClosed
  exact AnnularStripIncidence.intersection_of_two_common_traces h0 h1 S.complement_meet
    T.first_complement_traces.1 T.first_complement_traces.2
    T.second_complement_traces.1 T.second_complement_traces.2

end RauzyN4.ActualMeridianMarkedCut.Data

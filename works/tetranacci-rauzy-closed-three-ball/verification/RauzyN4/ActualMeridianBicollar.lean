import RauzyN4.ActualMeridianMatchingStrips

/-!
An adapted bicollar of the boundary of the actual meridian disk.
The first strip remains in the original first trace; the second
strip keeps its entire parameter and the three original band marks.
No bicollar, transition map or orientation choice is external input.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMeridianBicollar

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

structure Data
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
    {S : RelativeAnnulusSeam.Coordinates C} (D : ActualAnnularMeridian.Data S) where
  strips : ActualMeridianMatchingStrips.Data D
  first : ℝ × ℝ → E
  first_homeomorph : IsPLHomeomorphOn first Rect strips.firstRegion
  first_center : ∀ t ∈ I, first (t, 0) = D.crossing t
  first_end0 : ∀ s ∈ J, first (0, s) = strips.second (0, s)
  first_end1 : ∀ s ∈ J, first (1, s) = strips.second (1, s)
  first_proper : ∀ p ∈ Rect,
    first p ∈ (boundaryComplex 2 S.trace0).space ↔ p.1 = 0 ∨ p.1 = 1
  map : E × ℝ → E
  product : IsPLHomeomorphOn map ((D.parameter '' Circle) ×ˢ J)
    (strips.firstRegion ∪ strips.secondRegion)
  in_boundary : strips.firstRegion ∪ strips.secondRegion ⊆
    (boundaryComplex 3 C.neighborhood).space
  middle : ∀ x ∈ D.parameter '' Circle, map (x, 0) = x
  on_first : ∀ t ∈ I, ∀ s ∈ J, map (D.crossing t, s) = first (t, s)
  on_second : ∀ t ∈ I, ∀ s ∈ J,
    map (S.complementMap (D.base, t), s) = strips.second (t, s)

/-- The entire actual meridian boundary is used as the central
circle.  The original complementary strip is kept pointwise. -/
theorem exists_actual_bicollar
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1)
    {S : RelativeAnnulusSeam.Coordinates C} (D : ActualAnnularMeridian.Data S) :
    Nonempty (Data D) := by
  letI : Finite C.neighborhood.faces := C.finite_neighborhood.to_subtype
  let K := boundaryComplex 3 C.neighborhood
  letI : Finite K.faces := (boundaryComplex_faces_finite 3 C.neighborhood).to_subtype
  obtain ⟨hK, -, hor, -⟩ :=
    RelativeAnnulusCutBoundary.actual_boundary_connected_orientable_euler_zero
      N hN hNor C hf hproper
  obtain ⟨T⟩ := ActualMeridianMatchingStrips.exists_actual_matching_strips D
  have hPK : T.firstRegion ⊆ K.space := fun _ hx =>
    (S.trace0_boundary (T.first_in_trace hx)).1
  have hQK : T.secondRegion ⊆ K.space := fun _ hx =>
    S.complement_cover.subset (Or.inr (T.second_in_complement hx))
  have hc0 : T.first (0, 0) = T.second (0, 0) :=
    (T.first_center 0 (by norm_num)).trans
      (D.crossing_zero.trans (T.second_center 0 (by norm_num)).symm)
  have hc1 : T.first (1, 0) = T.second (1, 0) :=
    (T.first_center 1 (by norm_num)).trans
      (D.crossing_one.trans (T.second_center 1 (by norm_num)).symm)
  obtain ⟨A, ρ, hA, hAcore, -, hρ, hρ0, hρA, hρB⟩ :=
    TwoStripBicollar.exists_bicollar_preserving_second_strip K
      hK.isCombinatorialManifoldWithBoundary hor T.first_homeomorph T.second_homeomorph
      hPK hQK T.end0 T.end1 hc0 hc1 T.meet
  have hfirstImage : TwoStripBicollar.coreImage T.first = D.crossing '' I :=
    (show EqOn (fun t : ℝ => T.first (t, 0)) D.crossing I from T.first_center).image_eq
  have hsecondImage : TwoStripBicollar.coreImage T.second =
      (fun t : ℝ => S.complementMap (D.base, t)) '' I :=
    (show EqOn (fun t : ℝ => T.second (t, 0))
      (fun t : ℝ => S.complementMap (D.base, t)) I from T.second_center).image_eq
  have hrim : TwoStripBicollar.coreImage T.first ∪ TwoStripBicollar.coreImage T.second =
      D.parameter '' Circle := by
    rw [hfirstImage, hsecondImage]
    exact D.parameter_boundary.symm
  rw [hrim] at hρ hρ0
  have hA0 (s : ℝ) (hs : s ∈ J) : A (0, s) = T.second (0, s) :=
    (hρA 0 (by norm_num) s hs).symm.trans
      ((congrArg (fun x => ρ (x, s)) hc0).trans (hρB 0 (by norm_num) s hs))
  have hA1 (s : ℝ) (hs : s ∈ J) : A (1, s) = T.second (1, s) :=
    (hρA 1 (by norm_num) s hs).symm.trans
      ((congrArg (fun x => ρ (x, s)) hc1).trans (hρB 1 (by norm_num) s hs))
  have hAend0 : (fun s : ℝ => A (0, s)) '' J =
      (fun s : ℝ => T.first (0, s)) '' J :=
    (show EqOn (fun s : ℝ => A (0, s)) (fun s : ℝ => T.second (0, s)) J from hA0).image_eq.trans T.end0
  have hAend1 : (fun s : ℝ => A (1, s)) '' J =
      (fun s : ℝ => T.first (1, s)) '' J :=
    (show EqOn (fun s : ℝ => A (1, s)) (fun s : ℝ => T.second (1, s)) J from hA1).image_eq.trans T.end1
  have hAproper (p : ℝ × ℝ) (hp : p ∈ Rect) :
      A p ∈ (boundaryComplex 2 S.trace0).space ↔ p.1 = 0 ∨ p.1 = 1 := by
    constructor
    · intro hpb
      obtain ⟨q, hq, hqeq⟩ := T.first_homeomorph.bijOn.surjOn (hA.bijOn.mapsTo hp)
      have hqb : T.first q ∈ (boundaryComplex 2 S.trace0).space := hqeq.symm ▸ hpb
      rcases (T.first_proper q hq).mp hqb with hq0 | hq1
      · have htarget : A p ∈ (fun s : ℝ => T.first (0, s)) '' J :=
          ⟨q.2, hq.2, (congrArg T.first (show q = (0, q.2) from Prod.ext hq0 rfl)).symm.trans hqeq⟩
        obtain ⟨s, hs, hse⟩ := hAend0.symm.subset htarget
        have he := hA.bijOn.injOn ⟨by norm_num, hs⟩ hp hse
        exact Or.inl (congrArg Prod.fst he).symm
      · have htarget : A p ∈ (fun s : ℝ => T.first (1, s)) '' J :=
          ⟨q.2, hq.2, (congrArg T.first (show q = (1, q.2) from Prod.ext hq1 rfl)).symm.trans hqeq⟩
        obtain ⟨s, hs, hse⟩ := hAend1.symm.subset htarget
        have he := hA.bijOn.injOn ⟨by norm_num, hs⟩ hp hse
        exact Or.inr (congrArg Prod.fst he).symm
    · rintro (h0 | h1)
      · have hpEnd : A p ∈ (fun s : ℝ => A (0, s)) '' J :=
          ⟨p.2, hp.2, (congrArg A (show p = (0, p.2) from Prod.ext h0 rfl)).symm⟩
        obtain ⟨s, hs, hse⟩ := hAend0.subset hpEnd
        exact hse ▸ (T.first_proper (0, s) ⟨by norm_num, hs⟩).mpr (Or.inl rfl)
      · have hpEnd : A p ∈ (fun s : ℝ => A (1, s)) '' J :=
          ⟨p.2, hp.2, (congrArg A (show p = (1, p.2) from Prod.ext h1 rfl)).symm⟩
        obtain ⟨s, hs, hse⟩ := hAend1.subset hpEnd
        exact hse ▸ (T.first_proper (1, s) ⟨by norm_num, hs⟩).mpr (Or.inr rfl)
  refine ⟨{
    strips := T
    first := A
    first_homeomorph := hA
    first_center := fun t ht => (hAcore t ht).trans (T.first_center t ht)
    first_end0 := hA0
    first_end1 := hA1
    first_proper := hAproper
    map := ρ
    product := hρ
    in_boundary := union_subset hPK hQK
    middle := hρ0
    on_first := ?_
    on_second := ?_ }⟩
  · intro t ht s hs
    rw [← T.first_center t ht]
    exact hρA t ht s hs
  · intro t ht s hs
    rw [← T.second_center t ht]
    exact hρB t ht s hs

/-- The original annulus cut alone produces the meridian disk and
its adapted actual wall; neither object is supplied by the caller. -/
theorem exists_actual_meridian_with_bicollar
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) :
    ∃ (S : RelativeAnnulusSeam.Coordinates C) (D : ActualAnnularMeridian.Data S),
      Nonempty (Data D) := by
  obtain ⟨S⟩ := RelativeAnnulusSeam.exists_coordinates N hN hNor C hf hproper
  obtain ⟨D⟩ := ActualAnnularMeridian.exists_for_coordinates N hN hNor C hf S
  exact ⟨S, D, exists_actual_bicollar N hN hNor C hf hproper D⟩

end RauzyN4.ActualMeridianBicollar

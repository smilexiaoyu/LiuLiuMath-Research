import RauzyN4.AnnularProperArcStrip
import RauzyN4.MatchedCircleStrip
import RauzyN4.TwoStripBicollar

/-!
Actual matching strips for the actual meridian.  The end circle
coordinates, common shrinking width, second strip and all four old
band incidences are derived internally from the constructed meridian
and the original complementary annulus coordinate.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMeridianMatchingStrips

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I
private abbrev Rect : Set (ℝ × ℝ) := I ×ˢ J
private abbrev End (A : ℝ × ℝ → E) (i : ℝ) := (fun s : ℝ => A (i, s)) '' J

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

private theorem end_parameter {P : Set E} {A : ℝ × ℝ → E}
    (hA : IsPLHomeomorphOn A Rect P) {i : ℝ} (hi : i ∈ I) :
    IsPLHomeomorphOn (fun s : ℝ => A (i, s)) J (End A i) := by
  have hpair : IsPLHomeomorphOn (fun s : ℝ => (i, s)) J (({i} : Set ℝ) ×ˢ J) := by
    have hp := isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const i (P := J)
    have hs := TwoStripMonodromy.swap_rectangle (-1) 1 i i
    rw [Icc_self] at hs
    exact hp.trans hs
  have hsub : ({i} : Set ℝ) ×ˢ J ⊆ Rect := by
    intro p hp
    exact ⟨(show p.1 = i from hp.1).symm ▸ hi, hp.2⟩
  have hh := hpair.trans (hA.restrict
    ((isHPolytope_singleton i).isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  have he : A '' (({i} : Set ℝ) ×ˢ J) = End A i := by
    rw [← hpair.image_eq, image_image]
  exact he ▸ hh

private theorem endpoint_circle_parameter
    {P Q : Set E} {g : (Fin 3 → ℝ) × ℝ → E} {A : ℝ × ℝ → E}
    (hg : IsPLHomeomorphOn g Cylinder Q) (hA : IsPLHomeomorphOn A Rect P)
    {i : ℝ} (hi : i ∈ I)
    (hend : ∀ s ∈ J, A (i, s) ∈ g '' (Circle ×ˢ {i}))
    {z : Fin 3 → ℝ} (hz : z ∈ Circle) (hcenter : A (i, 0) = g (z, i)) :
    ∃ c : ℝ → (Fin 3 → ℝ),
      IsPLHomeomorphOn c J (c '' J) ∧ MapsTo c J Circle ∧ c 0 = z ∧
      ∀ s ∈ J, g (c s, i) = A (i, s) := by
  let gi : (Fin 3 → ℝ) → E := fun x => g (x, i)
  let Z : Set E := g '' (Circle ×ˢ {i})
  have hpair := circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_prod_const i
  have hlevel : Circle ×ˢ {i} ⊆ Cylinder := by
    intro p hp
    exact ⟨hp.1, (show p.2 = i from hp.2).symm ▸ hi⟩
  have hgi : IsPLHomeomorphOn gi Circle Z := hpair.trans
    (hg.restrict (circle_isPLSphere.isPolyhedron.prod (isHPolytope_singleton i).isPolyhedron)
      hlevel)
  have hAi := end_parameter hA hi
  have hAiPoly : IsPolyhedron (End A i) :=
    ((isPLBall_Icc (show (-1 : ℝ) < 1 from by norm_num)).of_isPLHomeomorphOn hAi).isPolyhedron
  have hAiZ : End A i ⊆ Z := by
    rintro y ⟨s, hs, rfl⟩
    exact hend s hs
  let c : ℝ → (Fin 3 → ℝ) := fun s => Function.invFunOn gi Circle (A (i, s))
  have hci := hAi.trans (hgi.symm.restrict hAiPoly hAiZ)
  have hc : IsPLHomeomorphOn c J (c '' J) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      hci.isPiecewiseAffineOn hci.bijOn.injOn.bijOn_image
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · intro s hs
    exact hgi.symm.bijOn.mapsTo (hend s hs)
  · change Function.invFunOn gi Circle (A (i, 0)) = z
    rw [hcenter]
    exact hgi.bijOn.invOn_invFunOn.1 hz
  · intro s hs
    exact hgi.bijOn.invOn_invFunOn.2 (hend s hs)

private theorem image_level
    {F : Type*} {g : F × ℝ → E} {c : ℝ → F} {T : Set ℝ} (i : ℝ) :
    g '' ((c '' T) ×ˢ {i}) = (fun s : ℝ => g (c s, i)) '' T := by
  apply Subset.antisymm
  · rintro y ⟨p, ⟨⟨s, hs, hcs⟩, hpi⟩, hpy⟩
    have hep : p = (c s, i) := Prod.ext hcs.symm hpi
    exact ⟨s, hs, (congrArg g hep).symm.trans hpy⟩
  · rintro y ⟨s, hs, rfl⟩
    exact ⟨(c s, i), ⟨⟨s, hs, rfl⟩, rfl⟩, rfl⟩

private theorem mem_band_iff
    {Q : Set E} {g : (Fin 3 → ℝ) × ℝ → E}
    (hg : IsPLHomeomorphOn g Cylinder Q) {T : Set ℝ} (hTI : T ⊆ I)
    {p : (Fin 3 → ℝ) × ℝ} (hp : p ∈ Cylinder) :
    g p ∈ g '' (Circle ×ˢ T) ↔ p.2 ∈ T := by
  constructor
  · rintro ⟨q, hq, hqeq⟩
    have he : q = p := hg.bijOn.injOn ⟨hq.1, hTI hq.2⟩ hp hqeq
    exact (congrArg Prod.snd he) ▸ hq.2
  · intro hpT
    exact ⟨p, ⟨hp.1, hpT⟩, rfl⟩

structure Data
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
    {S : RelativeAnnulusSeam.Coordinates C} (D : ActualAnnularMeridian.Data S) where
  firstRegion : Set E
  secondRegion : Set E
  first : ℝ × ℝ → E
  second : ℝ × ℝ → E
  first_homeomorph : IsPLHomeomorphOn first Rect firstRegion
  second_homeomorph : IsPLHomeomorphOn second Rect secondRegion
  first_in_trace : firstRegion ⊆ S.trace0.space
  second_in_complement : secondRegion ⊆ S.complement.space
  first_center : ∀ t ∈ I, first (t, 0) = D.crossing t
  second_center : ∀ t ∈ I, second (t, 0) = S.complementMap (D.base, t)
  end0 : End second 0 = End first 0
  end1 : End second 1 = End first 1
  meet : firstRegion ∩ secondRegion = End first 0 ∪ End first 1
  first_proper : ∀ p ∈ Rect,
    first p ∈ (boundaryComplex 2 S.trace0).space ↔ p.1 = 0 ∨ p.1 = 1
  second_lower : ∀ p ∈ Rect,
    second p ∈ S.complementMap '' (Circle ×ˢ Icc (0 : ℝ) S.lowerLevel) ↔
      p.1 ∈ Icc (0 : ℝ) S.lowerLevel
  second_middle : ∀ p ∈ Rect, second p ∈ S.trace1.space ↔
    p.1 ∈ Icc S.lowerLevel S.upperLevel
  second_upper : ∀ p ∈ Rect,
    second p ∈ S.complementMap '' (Circle ×ˢ Icc S.upperLevel (1 : ℝ)) ↔
      p.1 ∈ Icc S.upperLevel (1 : ℝ)
  second_trace0 : ∀ p ∈ Rect,
    second p ∈ S.trace0.space ↔ p.1 = 0 ∨ p.1 = 1

/-- Produce the two actual matching strips, preserving the original
meridian center and all three complementary-band markings. -/
theorem exists_actual_matching_strips
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
    {S : RelativeAnnulusSeam.Coordinates C} (D : ActualAnnularMeridian.Data S) :
    Nonempty (Data D) := by
  letI : Finite S.trace0.faces := S.finite_trace0.to_subtype
  obtain ⟨W, R, hR, hW, hRcore, hRproper, hRend0, hRend1, -, -, -⟩ :=
    D.exists_actual_crossing_strip
  obtain ⟨c₀, hc₀, hc₀S, hc₀0, hgc₀⟩ := endpoint_circle_parameter
    S.complement_product hR (show (0 : ℝ) ∈ I from by norm_num)
      (fun s hs => S.complement_lower.symm.subset (hRend0 s hs)) D.base_mem
      ((hRcore 0 (by norm_num)).trans D.crossing_zero)
  obtain ⟨c₁, hc₁, hc₁S, hc₁0, hgc₁⟩ := endpoint_circle_parameter
    S.complement_product hR (show (1 : ℝ) ∈ I from by norm_num)
      (fun s hs => S.complement_upper.symm.subset (hRend1 s hs)) D.base_mem
      ((hRcore 1 (by norm_num)).trans D.crossing_one)
  obtain ⟨ε, V, B₀, hε, hε1, hB₀, hV, hB₀core, hB₀end0, hB₀end1,
      hB₀low, hB₀mid, hB₀high, hB₀zero, hB₀one⟩ :=
    MatchedCircleStrip.exists_actual_matching_strip circle_isPLSphere D.base_mem
      hc₀ hc₁ hc₀S hc₁S hc₀0 hc₁0 S.lower_pos S.levels_lt S.upper_lt_one
  have hsmall : Icc (-ε) ε ⊆ J := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hscale : IsPLHomeomorphOn (fun s : ℝ => ε * s) J (Icc (-ε) ε) := by
    have hh := isPLHomeomorphOn_mul_add_Icc (m := ε) (c := 0)
      (a := -1) (b := 1) (a' := -ε) (b' := ε) hε (by ring) (by ring)
    exact hh.congr (fun s _ => by change ε * s = ε * s + 0; rw [add_zero])
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) I I :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  let A : ℝ × ℝ → E := fun p => R (p.1, ε * p.2)
  let P : Set E := R '' (I ×ˢ Icc (-ε) ε)
  have hA : IsPLHomeomorphOn A Rect P := (hid.prodMap hscale).trans
    (hR.restrict (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
      (fun p hp => ⟨hp.1, hsmall hp.2⟩))
  have hPW : P ⊆ W := image_subset_iff.mpr
    (fun p hp => hR.bijOn.mapsTo ⟨hp.1, hsmall hp.2⟩)
  have hP : P ⊆ S.trace0.space := hPW.trans hW
  have hVpoly : IsPolyhedron V :=
    ((isPLBall_two_prod (isPLBall_Icc zero_lt_one)
      (isPLBall_Icc (show (-1 : ℝ) < 1 from by norm_num))).of_isPLHomeomorphOn hB₀).isPolyhedron
  let B : ℝ × ℝ → E := S.complementMap ∘ B₀
  let Q : Set E := S.complementMap '' V
  have hB : IsPLHomeomorphOn B Rect Q :=
    hB₀.trans (S.complement_product.restrict hVpoly hV)
  have hQ : Q ⊆ S.complement.space :=
    image_subset_iff.mpr (S.complement_product.bijOn.mapsTo.mono_left hV)
  have hAcore (t : ℝ) (ht : t ∈ I) : A (t, 0) = D.crossing t := by
    change R (t, ε * 0) = D.crossing t
    rw [mul_zero, hRcore t ht]
  have hBcore (t : ℝ) (ht : t ∈ I) : B (t, 0) = S.complementMap (D.base, t) := by
    change S.complementMap (B₀ (t, 0)) = _
    rw [hB₀core t ht]
  have hAend (i : ℝ) : End A i = (fun s : ℝ => R (i, s)) '' Icc (-ε) ε := by
    change ((fun s : ℝ => R (i, s)) ∘ fun s : ℝ => ε * s) '' J = _
    rw [image_comp, hscale.image_eq]
  have hBend (i : ℝ) : End B i = S.complementMap '' ((fun s : ℝ => B₀ (i, s)) '' J) := by
    rw [image_image]
    rfl
  have hend0 : End B 0 = End A 0 := by
    rw [hBend, hB₀end0, image_level, hAend]
    exact (show EqOn (fun s : ℝ => S.complementMap (c₀ s, 0))
      (fun s : ℝ => R (0, s)) (Icc (-ε) ε) from
      fun s hs => hgc₀ s (hsmall hs)).image_eq
  have hend1 : End B 1 = End A 1 := by
    rw [hBend, hB₀end1, image_level, hAend]
    exact (show EqOn (fun s : ℝ => S.complementMap (c₁ s, 1))
      (fun s : ℝ => R (1, s)) (Icc (-ε) ε) from
      fun s hs => hgc₁ s (hsmall hs)).image_eq
  have hcommon : S.trace0.space ∩ S.complement.space = (boundaryComplex 2 S.trace0).space := by
    rw [S.complement_meet, S.complement_lower, S.complement_upper,
      (PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus
        S.trace0 S.trace0_product).2]
    apply Subset.antisymm
    · rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨p, ⟨hp.1, Or.inl hp.2⟩, rfl⟩
      · exact ⟨p, ⟨hp.1, Or.inr hp.2⟩, rfl⟩
    · rintro x ⟨p, hp, rfl⟩
      rcases hp.2 with h0 | h1
      · exact Or.inl ⟨p, ⟨hp.1, h0⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp.1, h1⟩, rfl⟩
  have hAproper (p : ℝ × ℝ) (hp : p ∈ Rect) :
      A p ∈ (boundaryComplex 2 S.trace0).space ↔ p.1 = 0 ∨ p.1 = 1 :=
    hRproper (p.1, ε * p.2) ⟨hp.1, hsmall (hscale.bijOn.mapsTo hp.2)⟩
  have hmeet : P ∩ Q = End A 0 ∪ End A 1 := by
    apply Subset.antisymm
    · rintro x ⟨hxP, hxQ⟩
      obtain ⟨p, hp, hpx⟩ := hA.bijOn.surjOn hxP
      have hxbd : A p ∈ (boundaryComplex 2 S.trace0).space :=
        hpx.symm ▸ hcommon.subset ⟨hP hxP, hQ hxQ⟩
      rcases (hAproper p hp).mp hxbd with h0 | h1
      · exact Or.inl ⟨p.2, hp.2, (congrArg A (show p = (0, p.2) from Prod.ext h0 rfl)).symm.trans hpx⟩
      · exact Or.inr ⟨p.2, hp.2, (congrArg A (show p = (1, p.2) from Prod.ext h1 rfl)).symm.trans hpx⟩
    · intro x hx
      constructor
      · rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
        · exact hA.bijOn.mapsTo ⟨by norm_num, hs⟩
        · exact hA.bijOn.mapsTo ⟨by norm_num, hs⟩
      · rcases hx with hx | hx
        · obtain ⟨s, hs, rfl⟩ := hend0.symm.subset hx
          exact hB.bijOn.mapsTo ⟨by norm_num, hs⟩
        · obtain ⟨s, hs, rfl⟩ := hend1.symm.subset hx
          exact hB.bijOn.mapsTo ⟨by norm_num, hs⟩
  have hBparam (p : ℝ × ℝ) (hp : p ∈ Rect) : B₀ p ∈ Cylinder := hV (hB₀.bijOn.mapsTo hp)
  have hlowI : Icc (0 : ℝ) S.lowerLevel ⊆ I := fun _ ht =>
    ⟨ht.1, ht.2.trans (S.levels_lt.trans S.upper_lt_one).le⟩
  have hmidI : Icc S.lowerLevel S.upperLevel ⊆ I := fun _ ht =>
    ⟨S.lower_pos.le.trans ht.1, ht.2.trans S.upper_lt_one.le⟩
  have hhighI : Icc S.upperLevel (1 : ℝ) ⊆ I := fun _ ht =>
    ⟨(S.lower_pos.trans S.levels_lt).le.trans ht.1, ht.2⟩
  have hBtrace0 (p : ℝ × ℝ) (hp : p ∈ Rect) :
      B p ∈ S.trace0.space ↔ p.1 = 0 ∨ p.1 = 1 := by
    constructor
    · intro hpt
      have hh := S.complement_meet.subset ⟨hpt, hQ (hB.bijOn.mapsTo hp)⟩
      rcases hh with hh | hh
      · have hs : (B₀ p).2 = 0 := (mem_band_iff S.complement_product
          (show ({(0 : ℝ)} : Set ℝ) ⊆ I from fun x hx =>
            (show x = 0 from hx).symm ▸ (by norm_num)) (hBparam p hp)).mp hh
        exact Or.inl ((hB₀zero p hp).mp hs)
      · have hs : (B₀ p).2 = 1 := (mem_band_iff S.complement_product
          (show ({(1 : ℝ)} : Set ℝ) ⊆ I from fun x hx =>
            (show x = 1 from hx).symm ▸ (by norm_num)) (hBparam p hp)).mp hh
        exact Or.inr ((hB₀one p hp).mp hs)
    · intro ht
      have hm : B p ∈ End B 0 ∪ End B 1 := by
        rcases ht with h0 | h1
        · exact Or.inl ⟨p.2, hp.2, (congrArg B (show p = (0, p.2) from Prod.ext h0 rfl)).symm⟩
        · exact Or.inr ⟨p.2, hp.2, (congrArg B (show p = (1, p.2) from Prod.ext h1 rfl)).symm⟩
      rw [hend0, hend1] at hm
      exact hP (hmeet.symm.subset hm).1
  refine ⟨{
    firstRegion := P
    secondRegion := Q
    first := A
    second := B
    first_homeomorph := hA
    second_homeomorph := hB
    first_in_trace := hP
    second_in_complement := hQ
    first_center := hAcore
    second_center := hBcore
    end0 := hend0
    end1 := hend1
    meet := hmeet
    first_proper := hAproper
    second_lower := ?_
    second_middle := ?_
    second_upper := ?_
    second_trace0 := hBtrace0 }⟩
  · intro p hp
    exact (mem_band_iff S.complement_product hlowI (hBparam p hp)).trans (hB₀low p hp)
  · intro p hp
    rw [S.trace1_band]
    exact (mem_band_iff S.complement_product hmidI (hBparam p hp)).trans (hB₀mid p hp)
  · intro p hp
    exact (mem_band_iff S.complement_product hhighI (hBparam p hp)).trans (hB₀high p hp)

end RauzyN4.ActualMeridianMatchingStrips

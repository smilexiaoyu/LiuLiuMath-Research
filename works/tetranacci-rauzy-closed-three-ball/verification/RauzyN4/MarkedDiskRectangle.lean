import RauzyN4.PinnedLoopCompatible

/-!
An actual PL disk whose rim is the union of two marked PL arcs admits
a square parameterization that fixes all four specified boundary arc
parameters.  Three consecutive sides are prescribed subarcs of one
rim arc; the remaining side is the other rim arc.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MarkedDiskRectangle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private def vertical (c t : ℝ) : ℝ × ℝ := (c, 2 * t - 1)
private def horizontal (c t : ℝ) : ℝ × ℝ := (2 * t - 1, c)
private abbrev V (c : ℝ) : Set (ℝ × ℝ) := ({c} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1
private abbrev H (c : ℝ) : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ ({c} : Set ℝ)

private theorem vertical_homeomorph (c : ℝ) :
    IsPLHomeomorphOn (vertical c) (Icc (0 : ℝ) 1) (V c) := by
  have hl : IsPiecewiseAffineOn (fun t : ℝ => 2 * t - 1) (Icc (0 : ℝ) 1) := by
    have ht := isPLHomeomorphOn_mul_add_Icc (m := 2) (c := -1)
      (a := 0) (b := 1) (a' := -1) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
    simpa only [sub_eq_add_neg] using ht.isPiecewiseAffineOn
  have hc : IsPiecewiseAffineOn (fun _ : ℝ => c) (Icc (0 : ℝ) 1) :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.const ℝ ℝ c) isHPolytope_Icc
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron (hc.prod_mk hl)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact ⟨rfl, by constructor <;> linarith [ht.1, ht.2]⟩
  · intro t _ s _ he
    have he2 := congrArg Prod.snd he
    change 2 * t - 1 = 2 * s - 1 at he2
    linarith
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨(y + 1) / 2, by constructor <;> linarith [hy.1, hy.2], ?_⟩
    exact Prod.ext hx.symm (by dsimp only [vertical]; ring)

private theorem horizontal_homeomorph (c : ℝ) :
    IsPLHomeomorphOn (horizontal c) (Icc (0 : ℝ) 1) (H c) := by
  have hl : IsPiecewiseAffineOn (fun t : ℝ => 2 * t - 1) (Icc (0 : ℝ) 1) := by
    have ht := isPLHomeomorphOn_mul_add_Icc (m := 2) (c := -1)
      (a := 0) (b := 1) (a' := -1) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
    simpa only [sub_eq_add_neg] using ht.isPiecewiseAffineOn
  have hc : IsPiecewiseAffineOn (fun _ : ℝ => c) (Icc (0 : ℝ) 1) :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.const ℝ ℝ c) isHPolytope_Icc
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    isHPolytope_Icc.isPolyhedron (hl.prod_mk hc)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact ⟨by constructor <;> linarith [ht.1, ht.2], rfl⟩
  · intro t _ s _ he
    have he1 := congrArg Prod.fst he
    change 2 * t - 1 = 2 * s - 1 at he1
    linarith
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨(x + 1) / 2, by constructor <;> linarith [hx.1, hx.2], ?_⟩
    exact Prod.ext (by dsimp only [horizontal]; ring) hy.symm

private theorem hvpoly (c : ℝ) : IsPolyhedron (V c) :=
  (isHPolytope_singleton c).isPolyhedron.prod isHPolytope_Icc.isPolyhedron

private theorem hhpoly (c : ℝ) : IsPolyhedron (H c) :=
  isHPolytope_Icc.isPolyhedron.prod (isHPolytope_singleton c).isPolyhedron

private theorem reverse_interval :
    IsPLHomeomorphOn (fun t : ℝ => 1 - t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.const ℝ ℝ (1 : ℝ) - AffineMap.id ℝ ℝ) isHPolytope_Icc)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    change 1 - t ∈ Icc (0 : ℝ) 1
    constructor <;> linarith [ht.1, ht.2]
  · intro s _ t _ hst
    change 1 - s = 1 - t at hst
    linarith
  · intro t ht
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    change 1 - (1 - t) = t
    ring

/-- The boundary-image theorem in the actual real product plane. -/
theorem image_boundary_eq_frontier
    {P : Set (ℝ × ℝ)} {r : (Fin 3 → ℝ) → ℝ × ℝ}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) P) :
    r '' stdSimplexBoundary 2 = frontier P := by
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hP : IsPolyhedron P := (show IsPLBall 2 P from ⟨r, hr⟩).isPolyhedron
  have he : IsPLHomeomorphOn e P (e '' P) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
      ((isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hP (subset_univ _)) e.injective.injOn.bijOn_image
  have h := (hr.trans he).image_stdSimplexBoundary_eq_frontier
  rw [image_comp] at h
  have hefront : e '' frontier P = frontier (e '' P) := e.toHomeomorph.image_frontier P
  rw [← hefront] at h
  exact (Set.image_injective.mpr e.injective) h

private theorem hv_inter_h {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) : V a ∩ H b = {(a, b)} := by
  ext p
  constructor
  · intro hp
    exact Prod.ext hp.1.1 hp.2.2
  · intro hp
    have hp' : p = (a, b) := hp
    subst p
    exact ⟨⟨rfl, hb⟩, ⟨ha, rfl⟩⟩

private theorem hv_opposite : V (-1) ∩ V 1 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hm : p.1 = -1 := hp.1.1
  have hp1 : p.1 = 1 := hp.2.1
  linarith

private theorem hh_opposite : H (-1) ∩ H 1 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hm : p.2 = -1 := hp.1.2
  have hp1 : p.2 = 1 := hp.2.2
  linarith

private theorem square_boundary_cover :
    V (-1) ∪ ((H (-1) ∪ V 1) ∪ H 1) = spliceSquareBoundary := by
  ext p
  constructor
  · rintro (h | ((h | h) | h))
    · refine ⟨⟨?_, h.2⟩, Or.inl h.1⟩
      have hp : p.1 = -1 := h.1
      rw [hp]
      norm_num
    · refine ⟨⟨h.1, ?_⟩, Or.inr (Or.inr (Or.inl h.2))⟩
      have hp : p.2 = -1 := h.2
      rw [hp]
      norm_num
    · refine ⟨⟨?_, h.2⟩, Or.inr (Or.inl h.1)⟩
      have hp : p.1 = 1 := h.1
      rw [hp]
      norm_num
    · refine ⟨⟨h.1, ?_⟩, Or.inr (Or.inr (Or.inr h.2))⟩
      have hp : p.2 = 1 := h.2
      rw [hp]
      norm_num
  · rintro ⟨hp, h | h | h | h⟩
    · exact Or.inl ⟨h, hp.2⟩
    · exact Or.inr (Or.inl (Or.inr ⟨h, hp.2⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨hp.1, h⟩))
    · exact Or.inr (Or.inr ⟨hp.1, h⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem adjacent_images_inter {β : ℝ → E}
    (hβ : InjOn β (Icc (0 : ℝ) 1)) {l m u : ℝ}
    (hl : 0 ≤ l) (hlm : l ≤ m) (hmu : m ≤ u) (hu : u ≤ 1) :
    β '' Icc l m ∩ β '' Icc m u = {β m} := by
  ext x
  constructor
  · rintro ⟨⟨s, hs, hsx⟩, ⟨t, ht, htx⟩⟩
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans hl hs.1, by linarith [hs.2]⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], le_trans ht.2 hu⟩
    have hst := hβ hsI htI (hsx.trans htx.symm)
    have hsm : s = m := by linarith [hs.2, ht.1]
    rw [hsm] at hsx
    exact hsx.symm
  · intro hx
    have hxe : x = β m := hx
    subst x
    exact ⟨⟨m, ⟨hlm, le_rfl⟩, rfl⟩, ⟨m, ⟨le_rfl, hmu⟩, rfl⟩⟩

private theorem adjacent_images_union (β : ℝ → E) {l m u : ℝ}
    (hlm : l ≤ m) (hmu : m ≤ u) :
    β '' Icc l m ∪ β '' Icc m u = β '' Icc l u := by
  rw [← image_union]
  congr 1
  ext t
  constructor
  · rintro (h | h)
    · exact ⟨h.1, le_trans h.2 hmu⟩
    · exact ⟨le_trans hlm h.1, h.2⟩
  · intro h
    rcases le_total t m with htm | hmt
    · exact Or.inl ⟨h.1, htm⟩
    · exact Or.inr ⟨hmt, h.2⟩

/-- All four boundary parameters are fixed pointwise by the produced
square map.  The two subdivision levels are actual specified values. -/
theorem exists_marked_square
    {D : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc (0 : ℝ) 1) (α '' Icc (0 : ℝ) 1))
    (hβ : IsPLHomeomorphOn β (Icc (0 : ℝ) 1) (β '' Icc (0 : ℝ) 1))
    (h0 : α 0 = β 0) (h1 : α 1 = β 1)
    (hinter : α '' Icc (0 : ℝ) 1 ∩ β '' Icc (0 : ℝ) 1 = {β 0, β 1})
    (hboundary : r '' stdSimplexBoundary 2 = α '' Icc (0 : ℝ) 1 ∪ β '' Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ G : ℝ × ℝ → E, IsPLHomeomorphOn G spliceSquare D ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (-1, 2 * t - 1) = α t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (2 * t - 1, -1) = β (a * t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (1, 2 * t - 1) = β ((b - a) * t + a)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (1 - 2 * t, 1) = β ((1 - b) * t + b)) := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hminus : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hplus : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hsub0 : Icc (0 : ℝ) a ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ht.1, by linarith [ht.2]⟩
  have hsub1 : Icc a b ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub2 : Icc b (1 : ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hb0 : IsPLHomeomorphOn (fun t => β (a * t)) (Icc (0 : ℝ) 1) (β '' Icc 0 a) := by
    have htime := isPLHomeomorphOn_mul_add_Icc
      (m := a) (c := 0) (a := 0) (b := 1) (a' := 0) (b' := a) ha (by ring) (by ring)
    exact (htime.trans (hβ.restrict isHPolytope_Icc.isPolyhedron hsub0)).congr
      (fun t _ => by change β (a * t) = β (a * t + 0); rw [add_zero])
  have hb1 : IsPLHomeomorphOn (fun t => β ((b - a) * t + a))
      (Icc (0 : ℝ) 1) (β '' Icc a b) :=
    (isPLHomeomorphOn_mul_add_Icc (m := b - a) (c := a) (a := 0) (b := 1)
      (a' := a) (b' := b) (sub_pos.mpr hab) (by ring) (by ring)).trans
      (hβ.restrict isHPolytope_Icc.isPolyhedron hsub1)
  have hb2 : IsPLHomeomorphOn (fun t => β ((b - 1) * t + 1))
      (Icc (0 : ℝ) 1) (β '' Icc b 1) := by
    have ht := isPLHomeomorphOn_mul_add_Icc (m := 1 - b) (c := b) (a := 0) (b := 1)
      (a' := b) (b' := 1) (sub_pos.mpr hb) (by ring) (by ring)
    exact ((reverse_interval.trans ht).trans
      (hβ.restrict isHPolytope_Icc.isPolyhedron hsub2)).congr (fun t _ => by
        change β ((b - 1) * t + 1) = β ((1 - b) * (1 - t) + b)
        congr 1
        ring)
  let L := α ∘ Function.invFunOn (vertical (-1)) (Icc (0 : ℝ) 1)
  let B := (fun t => β (a * t)) ∘ Function.invFunOn (horizontal (-1)) (Icc (0 : ℝ) 1)
  let R := (fun t => β ((b - a) * t + a)) ∘ Function.invFunOn (vertical 1) (Icc (0 : ℝ) 1)
  let T := (fun t => β ((b - 1) * t + 1)) ∘ Function.invFunOn (horizontal 1) (Icc (0 : ℝ) 1)
  have hL := (vertical_homeomorph (-1)).symm.trans hα
  have hB := (horizontal_homeomorph (-1)).symm.trans hb0
  have hR := (vertical_homeomorph 1).symm.trans hb1
  have hT := (horizontal_homeomorph 1).symm.trans hb2
  have hLp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : L (vertical (-1) t) = α t := by
    change α (Function.invFunOn (vertical (-1)) (Icc (0 : ℝ) 1) (vertical (-1) t)) = α t
    rw [(vertical_homeomorph (-1)).bijOn.invOn_invFunOn.1 ht]
  have hBp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : B (horizontal (-1) t) = β (a * t) := by
    change β (a * Function.invFunOn (horizontal (-1)) (Icc (0 : ℝ) 1) (horizontal (-1) t)) = _
    rw [(horizontal_homeomorph (-1)).bijOn.invOn_invFunOn.1 ht]
  have hRp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : R (vertical 1 t) = β ((b - a) * t + a) := by
    change β ((b - a) * Function.invFunOn (vertical 1) (Icc (0 : ℝ) 1) (vertical 1 t) + a) = _
    rw [(vertical_homeomorph 1).bijOn.invOn_invFunOn.1 ht]
  have hTp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : T (horizontal 1 t) = β ((b - 1) * t + 1) := by
    change β ((b - 1) * Function.invFunOn (horizontal 1) (Icc (0 : ℝ) 1) (horizontal 1 t) + 1) = _
    rw [(horizontal_homeomorph 1).bijOn.invOn_invFunOn.1 ht]
  have hB0 : B (-1, -1) = β 0 := by simpa [horizontal] using hBp 0 hI0
  have hB1 : B (1, -1) = β a := by
    have h := hBp 1 hI1
    norm_num [horizontal] at h
    exact h
  have hR0 : R (1, -1) = β a := by simpa [vertical] using hRp 0 hI0
  have hR1 : R (1, 1) = β b := by
    have h := hRp 1 hI1
    norm_num [vertical] at h
    exact h
  have hT0 : T (-1, 1) = β 1 := by simpa [horizontal] using hTp 0 hI0
  have hT1 : T (1, 1) = β b := by
    have h := hTp 1 hI1
    norm_num [horizontal] at h
    exact h
  have hL0 : L (-1, -1) = β 0 := by simpa [vertical, h0] using hLp 0 hI0
  have hL1 : L (-1, 1) = β 1 := by
    have h := hLp 1 hI1
    norm_num [vertical, h1] at h
    exact h
  have hBR : H (-1) ∩ V 1 = {(1, -1)} := by
    rw [inter_comm]
    exact hv_inter_h hplus hminus
  have hURT : (H (-1) ∪ V 1) ∩ H 1 = {(1, 1)} := by
    rw [union_inter_distrib_right, hh_opposite, empty_union]
    exact hv_inter_h hplus hplus
  have hLO : V (-1) ∩ ((H (-1) ∪ V 1) ∪ H 1) = {(-1, -1), (-1, 1)} := by
    rw [inter_union_distrib_left, inter_union_distrib_left,
      hv_inter_h hminus hminus, hv_opposite, union_empty, hv_inter_h hminus hplus]
    rfl
  have hβBR := adjacent_images_inter hβ.bijOn.injOn (l := 0) (m := a) (u := b)
    le_rfl ha.le hab.le hb.le
  obtain ⟨BR, hBRmap, hBRB, hBRR⟩ := exists_isPLHomeomorphOn_union (hhpoly (-1)) (hvpoly 1)
    hB hR (by
      intro x hx
      change B x = R x
      have he : x = (1, -1) := hBR.subset hx
      rw [he, hB1, hR0]) (by
      intro y hy
      have he : y = β a := hβBR.subset hy
      refine ⟨(1, -1), hBR.symm.subset rfl, ?_⟩
      exact hB1.trans he.symm)
  rw [adjacent_images_union β ha.le hab.le] at hBRmap
  have hBR1 : BR (1, 1) = β b :=
    (hBRR (by exact ⟨rfl, hplus⟩)).trans hR1
  have hβOT := adjacent_images_inter hβ.bijOn.injOn (l := 0) (m := b) (u := 1)
    le_rfl (le_of_lt (lt_trans ha hab)) hb.le le_rfl
  obtain ⟨O, hO, hOBR, hOT⟩ := exists_isPLHomeomorphOn_union
    ((hhpoly (-1)).union (hvpoly 1)) (hhpoly 1) hBRmap hT (by
      intro x hx
      change BR x = T x
      have he : x = (1, 1) := hURT.subset hx
      rw [he, hBR1, hT1]) (by
      intro y hy
      have he : y = β b := hβOT.subset hy
      exact ⟨(1, 1), hURT.symm.subset rfl, hBR1.trans he.symm⟩)
  rw [adjacent_images_union β (le_of_lt (lt_trans ha hab)) hb.le] at hO
  have hOB : EqOn O B (H (-1)) := fun x hx => (hOBR (Or.inl hx)).trans (hBRB hx)
  have hOR : EqOn O R (V 1) := fun x hx => (hOBR (Or.inr hx)).trans (hBRR hx)
  have hO0 : O (-1, -1) = β 0 :=
    (hOB (show ((-1 : ℝ), (-1 : ℝ)) ∈ H (-1) from ⟨hminus, rfl⟩)).trans hB0
  have hO1 : O (-1, 1) = β 1 :=
    (hOT (show ((-1 : ℝ), (1 : ℝ)) ∈ H 1 from ⟨hminus, rfl⟩)).trans hT0
  obtain ⟨G, hG, hGL, hGO⟩ := exists_isPLHomeomorphOn_union (hvpoly (-1))
    (((hhpoly (-1)).union (hvpoly 1)).union (hhpoly 1)) hL hO (by
      intro x hx
      change L x = O x
      rcases hLO.subset hx with he | he
      · have he' : x = (-1, -1) := he
        rw [he', hL0, hO0]
      · have he' : x = (-1, 1) := he
        rw [he', hL1, hO1]) (by
      intro y hy
      rcases hinter.subset hy with he | he
      · have he' : y = β 0 := he
        exact ⟨(-1, -1), hLO.symm.subset (Or.inl rfl), hL0.trans he'.symm⟩
      · have he' : y = β 1 := he
        exact ⟨(-1, 1), hLO.symm.subset (Or.inr rfl), hL1.trans he'.symm⟩)
  rw [square_boundary_cover] at hG
  obtain ⟨s, hs⟩ := isPLBall_spliceSquare
  have hsbd : s '' stdSimplexBoundary 2 = spliceSquareBoundary :=
    (image_boundary_eq_frontier hs).trans spliceSquareBoundary_eq_frontier.symm
  have hGbd : IsPLHomeomorphOn G (s '' stdSimplexBoundary 2) (r '' stdSimplexBoundary 2) := by
    rw [hsbd, hboundary]
    exact hG
  obtain ⟨F, hF, hFG⟩ := exists_isPLHomeomorphOn_of_stdSimplexBoundary hs hr hGbd
  rw [hsbd] at hFG
  have hleft (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F (vertical (-1) t) = α t := by
    have hmem := (vertical_homeomorph (-1)).bijOn.mapsTo ht
    exact (hFG (square_boundary_cover.subset (Or.inl hmem))).trans
      ((hGL hmem).trans (hLp t ht))
  have hbottom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F (horizontal (-1) t) = β (a * t) := by
    have hmem := (horizontal_homeomorph (-1)).bijOn.mapsTo ht
    exact (hFG (square_boundary_cover.subset (Or.inr (Or.inl (Or.inl hmem))))).trans
      ((hGO (Or.inl (Or.inl hmem))).trans ((hOB hmem).trans (hBp t ht)))
  have hright (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F (vertical 1 t) = β ((b - a) * t + a) := by
    have hmem := (vertical_homeomorph 1).bijOn.mapsTo ht
    exact (hFG (square_boundary_cover.subset (Or.inr (Or.inl (Or.inr hmem))))).trans
      ((hGO (Or.inl (Or.inr hmem))).trans ((hOR hmem).trans (hRp t ht)))
  have htop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F (horizontal 1 t) = β ((b - 1) * t + 1) := by
    have hmem := (horizontal_homeomorph 1).bijOn.mapsTo ht
    exact (hFG (square_boundary_cover.subset (Or.inr (Or.inr hmem)))).trans
      ((hGO (Or.inr hmem)).trans ((hOT hmem).trans (hTp t ht)))
  refine ⟨F, hF, hleft, hbottom, hright, ?_⟩
  intro t ht
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := htop (1 - t) ht'
  have hsource : horizontal 1 (1 - t) = (1 - 2 * t, 1) := by
    apply Prod.ext
    · dsimp only [horizontal]
      ring
    · rfl
  rw [hsource, show (b - 1) * (1 - t) + 1 = (1 - b) * t + b by ring] at h
  exact h

end RauzyN4.MarkedDiskRectangle

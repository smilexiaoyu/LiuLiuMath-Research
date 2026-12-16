import Mathlib

/-!
A boundary-fixed homeomorphism of the standard solid cube that pushes a
compact set, disjoint from the four side faces and the top, into any
prescribed bottom strip. The map and its inverse are explicit rational
functions in the vertical coordinate.
-/

noncomputable section

open Set

namespace RauzyN4.BingUnitCubeRelativeCap

set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev X := Fin 3 → ℝ
def carrier : Set X := Icc 0 1
abbrev Cube := ↥carrier

def bottom : Set Cube := {x | x.val 2 = 0}

def otherFaces : Set Cube :=
  {x | x.val 0 = 0 ∨ x.val 0 = 1 ∨ x.val 1 = 0 ∨ x.val 1 = 1 ∨ x.val 2 = 1}

private theorem limits (x : Cube) (k : Fin 3) : x.val k ∈ Icc (0 : ℝ) 1 :=
  ⟨x.property.1 k, x.property.2 k⟩

private theorem coord_cont (k : Fin 3) : Continuous (fun x : Cube => x.val k) :=
  (continuous_apply k).comp continuous_subtype_val

theorem cube_frontier (x : Cube) :
    x.val ∈ frontier carrier ↔ x ∈ bottom ∪ otherFaces := by
  have hi : x.val ∈ interior carrier ↔ ∀ k, 0 < x.val k ∧ x.val k < 1 := by
    change x.val ∈ interior (Icc (0 : X) 1) ↔ _
    rw [← Set.pi_univ_Icc, interior_pi_set finite_univ]
    simp only [Set.mem_univ_pi, interior_Icc, Pi.zero_apply, Pi.one_apply, Set.mem_Ioo]
  have hc : IsClosed carrier := isClosed_Icc
  rw [frontier, hc.closure_eq]
  constructor
  · intro hx
    by_contra h
    apply hx.2
    apply hi.mpr
    intro k
    change ¬ (x.val 2 = 0 ∨ x.val 0 = 0 ∨ x.val 0 = 1 ∨
      x.val 1 = 0 ∨ x.val 1 = 1 ∨ x.val 2 = 1) at h
    push_neg at h
    obtain ⟨h20,h00,h01,h10,h11,h21⟩ := h
    fin_cases k
    · exact ⟨lt_of_le_of_ne (limits x 0).1 h00.symm, lt_of_le_of_ne (limits x 0).2 h01⟩
    · exact ⟨lt_of_le_of_ne (limits x 1).1 h10.symm, lt_of_le_of_ne (limits x 1).2 h11⟩
    · exact ⟨lt_of_le_of_ne (limits x 2).1 h20.symm, lt_of_le_of_ne (limits x 2).2 h21⟩
  · intro hx
    refine ⟨x.property, ?_⟩
    intro hin
    have h := hi.mp hin
    change x.val 2 = 0 ∨ x.val 0 = 0 ∨ x.val 0 = 1 ∨
      x.val 1 = 0 ∨ x.val 1 = 1 ∨ x.val 2 = 1 at hx
    rcases hx with e|e|e|e|e|e <;>
      linarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]

theorem disjoint_otherFaces_iff (U : Set Cube) :
    Disjoint U otherFaces ↔ ∀ x ∈ U,
      0 < x.val 0 ∧ x.val 0 < 1 ∧ 0 < x.val 1 ∧ x.val 1 < 1 ∧ x.val 2 < 1 := by
  rw [Set.disjoint_left]
  constructor
  · intro h x hx
    have h' : x ∉ otherFaces := h hx
    change ¬ (x.val 0 = 0 ∨ x.val 0 = 1 ∨ x.val 1 = 0 ∨ x.val 1 = 1 ∨ x.val 2 = 1) at h'
    push_neg at h'
    obtain ⟨a,b,c,d,e⟩ := h'
    exact ⟨lt_of_le_of_ne (limits x 0).1 (Ne.symm a), lt_of_le_of_ne (limits x 0).2 b,
      lt_of_le_of_ne (limits x 1).1 (Ne.symm c), lt_of_le_of_ne (limits x 1).2 d,
      lt_of_le_of_ne (limits x 2).2 e⟩
  · intro h x hx he
    obtain ⟨a,b,c,d,e⟩ := h x hx
    change x.val 0 = 0 ∨ x.val 0 = 1 ∨ x.val 1 = 0 ∨ x.val 1 = 1 ∨ x.val 2 = 1 at he
    rcases he with he|he|he|he|he <;> linarith

private def fiber (c t : ℝ) : ℝ := c*t/(1-t+c*t)

private theorem denominator_pos {c t : ℝ} (hc : 0 < c) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1-t+c*t := by
  by_cases h : t = 1
  · subst t
    simpa using hc
  · have ht' : t < 1 := lt_of_le_of_ne ht.2 h
    linarith [mul_nonneg hc.le ht.1]

private theorem fiber_mem {c t : ℝ} (hc : 0 < c) (ht : t ∈ Icc (0 : ℝ) 1) :
    fiber c t ∈ Icc (0 : ℝ) 1 := by
  have hpos := denominator_pos hc ht
  refine ⟨div_nonneg (mul_nonneg hc.le ht.1) hpos.le, (div_le_iff₀ hpos).mpr ?_⟩
  linarith [ht.2]

private theorem fiber_mul {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    fiber a (fiber b t) = fiber (a*b) t := by
  apply (div_eq_div_iff (denominator_pos ha (fiber_mem hb ht)).ne'
    (denominator_pos (mul_pos ha hb) ht).ne').mpr
  unfold fiber
  field_simp [(denominator_pos hb ht).ne'] <;> ring

private theorem fiber_one (t : ℝ) : fiber 1 t = t := by simp [fiber]

private def withHeight (x : Cube) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Cube :=
  ⟨fun k => if k = 2 then t else x.val k,
    ⟨fun k => by
       change 0 ≤ (if k = 2 then t else x.val k)
       split <;> first | exact ht.1 | exact (limits x k).1,
     fun k => by
       change (if k = 2 then t else x.val k) ≤ 1
       split <;> first | exact ht.2 | exact (limits x k).2⟩⟩

private def vertical (s : Cube → ℝ) (hs : ∀ x, 0 < s x) (x : Cube) : Cube :=
  withHeight x (fiber (s x) (x.val 2)) (fiber_mem (hs x) (limits x 2))

private theorem vertical_two (s : Cube → ℝ) (hs : ∀ x, 0 < s x) (x : Cube) :
    (vertical s hs x).val 2 = fiber (s x) (x.val 2) := by simp [vertical, withHeight]

private theorem vertical_ne (s : Cube → ℝ) (hs : ∀ x, 0 < s x) (x : Cube) {k : Fin 3} (hk : k ≠ 2) :
    (vertical s hs x).val k = x.val k := by simp [vertical, withHeight, hk]

private theorem continuous_vertical (s : Cube → ℝ) (hs : ∀ x, 0 < s x) (sc : Continuous s) :
    Continuous (vertical s hs) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  change Continuous (fun x : Cube => (vertical s hs x).val k)
  by_cases h : k = 2
  · subst k
    simp only [vertical_two, fiber]
    exact (sc.mul (coord_cont 2)).div
      ((continuous_const.sub (coord_cont 2)).add (sc.mul (coord_cont 2)))
      (fun x => (denominator_pos (hs x) (limits x 2)).ne')
  · simpa only [vertical_ne s hs _ h] using coord_cont k

private theorem vertical_inverse {s q : Cube → ℝ} (hs : ∀ x, 0 < s x) (hq : ∀ x, 0 < q x)
    (h : ∀ x, q (vertical s hs x) * s x = 1) (x : Cube) :
    vertical q hq (vertical s hs x) = x := by
  apply Subtype.ext
  funext k
  by_cases hk : k = 2
  · subst k
    rw [vertical_two, vertical_two, fiber_mul (hq _) (hs x) (limits x 2), h, fiber_one]
  · rw [vertical_ne _ _ _ hk, vertical_ne _ _ _ hk]

private def horizontal (x : Cube) : ℝ :=
  min (min (x.val 0) (1-x.val 0)) (min (x.val 1) (1-x.val 1))

private def margin (x : Cube) : ℝ := min (horizontal x) (1-x.val 2)

private theorem horizontal_cont : Continuous horizontal :=
  ((coord_cont 0).min (continuous_const.sub (coord_cont 0))).min
    ((coord_cont 1).min (continuous_const.sub (coord_cont 1)))

private theorem margin_cont : Continuous margin :=
  horizontal_cont.min (continuous_const.sub (coord_cont 2))

private theorem horizontal_nonneg (x : Cube) : 0 ≤ horizontal x :=
  le_min (le_min (limits x 0).1 (sub_nonneg.mpr (limits x 0).2))
    (le_min (limits x 1).1 (sub_nonneg.mpr (limits x 1).2))

private def speed (d c : ℝ) (x : Cube) : ℝ := max c (1-horizontal x/d)

private theorem speed_pos {d c : ℝ} (hc : 0 < c) (x : Cube) : 0 < speed d c x :=
  hc.trans_le (le_max_left _ _)

private theorem speed_cont (d c : ℝ) : Continuous (speed d c) :=
  continuous_const.max (continuous_const.sub (horizontal_cont.div_const d))

private theorem speed_vertical (d c : ℝ) (s : Cube → ℝ) (hs : ∀ x, 0 < s x) (x : Cube) :
    speed d c (vertical s hs x) = speed d c x := by
  have h0 := vertical_ne s hs x (by decide : (0 : Fin 3) ≠ 2)
  have h1 := vertical_ne s hs x (by decide : (1 : Fin 3) ≠ 2)
  simp only [speed, horizontal, h0, h1]

private def capMap (d c : ℝ) (hc : 0 < c) : Cube ≃ₜ Cube where
  toFun := vertical (speed d c) (speed_pos hc)
  invFun := vertical (fun x => (speed d c x)⁻¹) (fun x => inv_pos.mpr (speed_pos hc x))
  left_inv := vertical_inverse (speed_pos hc) (fun x => inv_pos.mpr (speed_pos hc x))
    (fun x => by simp only [speed_vertical, inv_mul_cancel₀ (speed_pos hc x).ne'])
  right_inv := vertical_inverse (fun x => inv_pos.mpr (speed_pos hc x)) (speed_pos hc)
    (fun x => by simp only [speed_vertical, mul_inv_cancel₀ (speed_pos hc x).ne'])
  continuous_toFun := continuous_vertical _ _ (speed_cont d c)
  continuous_invFun := continuous_vertical _ _ ((speed_cont d c).inv₀ fun x => (speed_pos hc x).ne')

private theorem capMap_fixed {d c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (x : Cube)
    (hx : x ∈ bottom ∪ otherFaces) : capMap d c hc x = x := by
  apply Subtype.ext
  funext k
  by_cases hk : k = 2
  · subst k
    change (vertical (speed d c) (speed_pos hc) x).val 2 = x.val 2
    rw [vertical_two]
    change x.val 2 = 0 ∨ x.val 0 = 0 ∨ x.val 0 = 1 ∨ x.val 1 = 0 ∨ x.val 1 = 1 ∨
      x.val 2 = 1 at hx
    have sides (h : x.val 0 = 0 ∨ x.val 0 = 1 ∨ x.val 1 = 0 ∨ x.val 1 = 1) :
        horizontal x = 0 := by
      apply le_antisymm _ (horizontal_nonneg x)
      have r00 : horizontal x ≤ x.val 0 := (min_le_left _ _).trans (min_le_left _ _)
      have r01 : horizontal x ≤ 1-x.val 0 := (min_le_left _ _).trans (min_le_right _ _)
      have r10 : horizontal x ≤ x.val 1 := (min_le_right _ _).trans (min_le_left _ _)
      have r11 : horizontal x ≤ 1-x.val 1 := (min_le_right _ _).trans (min_le_right _ _)
      rcases h with h|h|h|h
      · exact r00.trans h.le
      · linarith
      · exact r10.trans h.le
      · linarith
    rcases hx with h|h|h|h|h|h
    · simp [h, fiber]
    · simp [speed, sides (Or.inl h), max_eq_right hc1, fiber_one]
    · simp [speed, sides (Or.inr (Or.inl h)), max_eq_right hc1, fiber_one]
    · simp [speed, sides (Or.inr (Or.inr (Or.inl h))), max_eq_right hc1, fiber_one]
    · simp [speed, sides (Or.inr (Or.inr (Or.inr h))), max_eq_right hc1, fiber_one]
    · simp [h, fiber, (speed_pos hc x).ne']
  · exact vertical_ne (speed d c) (speed_pos (d := d) hc) x hk

/-- All six faces are fixed pointwise. The entire compact set enters the open bottom strip. -/
theorem exists_relative_cap (U : Set Cube) (hU : IsCompact U) (hUE : Disjoint U otherFaces)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : Cube ≃ₜ Cube, (∀ x : Cube, x.val ∈ frontier carrier → H x = x) ∧
      ∀ x ∈ U, (H x).val 2 < ε := by
  by_cases hn : U.Nonempty
  · obtain ⟨w, hw, hm⟩ := hU.exists_isMinOn hn margin_cont.continuousOn
    let d := margin w
    have hd : 0 < d := by
      obtain ⟨a,b,c,d',e⟩ := (disjoint_otherFaces_iff U).mp hUE w hw
      exact lt_min (lt_min (lt_min a (sub_pos.mpr b)) (lt_min c (sub_pos.mpr d')))
        (sub_pos.mpr e)
    let c := min 1 (ε*d/2)
    have hc : 0 < c := lt_min zero_lt_one (by positivity)
    refine ⟨capMap d c hc, fun x hx => capMap_fixed hc (min_le_left _ _) x ((cube_frontier x).mp hx), ?_⟩
    intro x hx
    have hm' : d ≤ margin x := isMinOn_iff.mp hm x hx
    have hdx : d ≤ horizontal x := hm'.trans (min_le_left _ _)
    have hdt : d ≤ 1-x.val 2 := hm'.trans (min_le_right _ _)
    have hs : speed d c x = c := by
      apply max_eq_left
      have hratio : 1 ≤ horizontal x/d := (le_div_iff₀ hd).mpr (by simpa using hdx)
      linarith
    change (vertical (speed d c) (speed_pos hc) x).val 2 < ε
    rw [vertical_two, hs]
    apply (div_lt_iff₀ (denominator_pos hc (limits x 2))).mpr
    have ht := limits x 2
    have num : c*x.val 2 ≤ c := by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr ht.2)]
    have den : d ≤ 1-x.val 2+c*x.val 2 := by linarith [mul_nonneg hc.le ht.1]
    have hcap : c ≤ ε*d/2 := min_le_right _ _
    have gap : c < ε*d := by nlinarith [mul_pos hε hd]
    exact num.trans_lt (gap.trans_le (mul_le_mul_of_nonneg_left den hε.le))
  · exact ⟨Homeomorph.refl _, fun _ _ => rfl, fun x hx => False.elim (hn ⟨x,hx⟩)⟩

/-- A compact set disjoint from the bottom has a positive minimum height when nonempty. -/
theorem exists_relative_cap_disjoint (U K : Set Cube) (hU : IsCompact U) (hK : IsCompact K)
    (hUE : Disjoint U otherFaces) (hKD : Disjoint K bottom) :
    ∃ H : Cube ≃ₜ Cube, (∀ x : Cube, x.val ∈ frontier carrier → H x = x) ∧
      Disjoint (H '' U) K := by
  by_cases hn : K.Nonempty
  · obtain ⟨p, hp, hm⟩ := hK.exists_isMinOn hn (coord_cont 2).continuousOn
    have hp0 : p.val 2 ≠ 0 := Set.disjoint_left.mp hKD hp
    have hpos : 0 < p.val 2 := lt_of_le_of_ne (limits p 2).1 hp0.symm
    obtain ⟨H, fixed, small⟩ := exists_relative_cap U hU hUE (p.val 2) hpos
    refine ⟨H, fixed, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hk
    exact (not_lt_of_ge (isMinOn_iff.mp hm (H x) hk)) (small x hx)
  · refine ⟨Homeomorph.refl _, fun _ _ => rfl, Set.disjoint_left.mpr ?_⟩
    intro y _ hy
    exact hn ⟨y,hy⟩

end RauzyN4.BingUnitCubeRelativeCap

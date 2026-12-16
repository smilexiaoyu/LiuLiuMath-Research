import RauzyN4.BingOriginalTargetSeam

noncomputable section
open Set Metric Topology
open scoped ContinuousMap BigOperators
open DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.BingOriginalSphereRetraction RauzyN4.BingOriginalFineSideFaces
open RauzyN4.BingR148PullbackFaces RauzyN4.BingOriginalTargetSeam

namespace RauzyN4.BingTargetSeamPunctures

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000

private def center : CrossCoordinates := fun _ => 1 / 3

private theorem sum_three (y : CrossCoordinates) :
    (∑ i : Fin 3, y i) = y 0 + y 1 + y 2 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem south_model_mem : lift 0 center ∈ stdSimplexBoundary 3 := by
  refine ⟨⟨?_, ?_⟩, ⟨0, lift_zero _ _⟩⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [lift_zero]
    · rw [lift_succ]
      norm_num [center]
  · rw [Fin.sum_univ_succ, lift_zero]
    simp only [lift_succ, zero_add, sub_zero, one_mul]
    rw [sum_three]
    norm_num [center]

/-- The barycenter of the whole opposite face, at height zero. -/
def south (A : AdjacentFaces) : S2 :=
  parameter A.R A.subdivision ⟨lift 0 center, (space_eq_stdBoundary A).symm.subset south_model_mem⟩

abbrev north (A : AdjacentFaces) : S2 := pole A 0

theorem south_height (A : AdjacentFaces) : height A (south A) = 0 := by
  rw [south, height_parameter]
  exact lift_zero _ _

theorem north_height (A : AdjacentFaces) : height A (north A) = 1 :=
  pole_height_high A

theorem south_ne_north (A : AdjacentFaces) : south A ≠ north A := by
  intro h
  have he := congrArg (height A) h
  rw [south_height, north_height] at he
  exact zero_ne_one he

def punctured (A : AdjacentFaces) : Set S2 := {q | q ≠ south A ∧ q ≠ north A}

theorem isOpen_punctured (A : AdjacentFaces) : IsOpen (punctured A) := by
  change IsOpen (({south A} : Set S2)ᶜ ∩ ({north A} : Set S2)ᶜ)
  exact isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl

private theorem level_pos {A : AdjacentFaces} (T : Seam A) : 0 < T.t := by
  linarith [T.lower, T.l_lt]

private theorem level_lt_one {A : AdjacentFaces} (T : Seam A) : T.t < 1 := by
  linarith [T.t_lt, T.upper]

theorem level_subset_punctured {A : AdjacentFaces} (T : Seam A) :
    level A T.t ⊆ punctured A := by
  intro q hq
  change height A q = T.t at hq
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [south_height] at hq
    exact (level_pos T).ne' hq.symm
  · rintro rfl
    rw [north_height] at hq
    exact (level_lt_one T).ne hq.symm

private abbrev model (A : AdjacentFaces) (q : S2) : A.R.space :=
  (parameter A.R A.subdivision).symm q

private theorem tail_sum {x : SourceSpace} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    (∑ i : Fin 3, x i.succ) = 1 - x 0 := by
  have h := hx.2
  rw [Fin.sum_univ_succ] at h
  linarith

private theorem coordinate_le_one {x : SourceSpace} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    x 0 ≤ 1 := by
  have hs : 0 ≤ ∑ i : Fin 3, x i.succ := Finset.sum_nonneg fun i _ => hx.1 i.succ
  rw [tail_sum hx] at hs
  linarith

private theorem singleton_of_coordinate_one {x : SourceSpace} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (h1 : x 0 = 1) : x = Pi.single (0 : Fin 4) (1 : ℝ) := by
  have hz : ∑ i : Fin 3, x i.succ = 0 := by rw [tail_sum hx, h1, sub_self]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx.1 (Fin.succ i))).mp hz
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Pi.single_eq_same] using h1
  · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
    exact hi j (Finset.mem_univ _)

private theorem model_lt_one (A : AdjacentFaces) (q : punctured A) : (model A q.val).val 0 < 1 := by
  let x := model A q.val
  have hx := (space_eq_stdBoundary A).subset x.property
  apply lt_of_le_of_ne (coordinate_le_one hx.1)
  intro h1
  apply q.property.2
  apply (parameter A.R A.subdivision).symm.injective
  have hn : (model A (north A)).val = Pi.single (0 : Fin 4) (1 : ℝ) := by
    change ((parameter A.R A.subdivision).symm (pole A 0)).val = _
    rw [pole, Homeomorph.symm_apply_apply]
  exact Subtype.ext ((singleton_of_coordinate_one hx.1 h1).trans hn.symm)

private theorem normalized_mem_simplex {x : SourceSpace} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (h1 : x 0 < 1) : normalizedTail x ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun i => div_nonneg (hx.1 i.succ) (sub_pos.mpr h1).le, ?_⟩
  change (∑ i : Fin 3, x i.succ / (1 - x 0)) = 1
  rw [← Finset.sum_div, tail_sum hx, div_self (sub_pos.mpr h1).ne']

private theorem normalized_ne_center (A : AdjacentFaces) (q : punctured A) :
    normalizedTail (model A q.val).val ≠ center := by
  let x := model A q.val
  have hx := (space_eq_stdBoundary A).subset x.property
  have hb := model_lt_one A q
  intro hc
  have h0 : x.val 0 = 0 := by
    by_contra hne
    have hpos : 0 < x.val 0 := lt_of_le_of_ne (hx.1.1 0) (fun h => hne h.symm)
    obtain ⟨i, hi⟩ := (normalizedTail_mem_stdBoundary hx hpos hb).2
    change normalizedTail x.val i = 0 at hi
    rw [hc] at hi
    norm_num [center] at hi
  have he := lift_normalizedTail hb
  rw [h0, hc] at he
  apply q.property.1
  apply (parameter A.R A.subdivision).symm.injective
  have hs : (model A (south A)).val = lift 0 center := by
    change ((parameter A.R A.subdivision).symm (south A)).val = _
    rw [south, Homeomorph.symm_apply_apply]
  exact Subtype.ext (he.symm.trans hs.symm)

private def minimum (y : CrossCoordinates) : ℝ := min (y 0) (min (y 1) (y 2))

private theorem minimum_le (y : CrossCoordinates) (i : Fin 3) : minimum y ≤ y i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem minimum_attained (y : CrossCoordinates) : ∃ i : Fin 3, y i = minimum y := by
  by_cases h₀ : y 0 ≤ min (y 1) (y 2)
  · exact ⟨0, (min_eq_left h₀).symm⟩
  by_cases h₁ : y 1 ≤ y 2
  · exact ⟨1, by rw [minimum, min_eq_right (le_of_not_ge h₀), min_eq_left h₁]⟩
  · exact ⟨2, by rw [minimum, min_eq_right (le_of_not_ge h₀), min_eq_right (le_of_not_ge h₁)]⟩

private theorem minimum_lt {y : CrossCoordinates} (hy : y ∈ stdSimplex ℝ (Fin 3))
    (hne : y ≠ center) : minimum y < 1 / 3 := by
  have hs : y 0 + y 1 + y 2 = 1 := (sum_three y).symm.trans hy.2
  have h₀ := minimum_le y 0
  have h₁ := minimum_le y 1
  have h₂ := minimum_le y 2
  apply lt_of_le_of_ne (by linarith)
  intro heq
  apply hne
  have hy₀ : y 0 = (1 : ℝ) / 3 := by linarith
  have hy₁ : y 1 = (1 : ℝ) / 3 := by linarith
  have hy₂ : y 2 = (1 : ℝ) / 3 := by linarith
  funext i
  fin_cases i <;> first | exact hy₀ | exact hy₁ | exact hy₂

private def radial (y : CrossCoordinates) : CrossCoordinates :=
  fun i => (y i - minimum y) / (1 - 3 * minimum y)

private theorem radial_mem_boundary {y : CrossCoordinates} (hy : y ∈ stdSimplex ℝ (Fin 3))
    (hne : y ≠ center) : radial y ∈ stdSimplexBoundary 2 := by
  have hpos : 0 < 1 - 3 * minimum y := by linarith [minimum_lt hy hne]
  refine ⟨⟨fun i => div_nonneg (sub_nonneg.mpr (minimum_le y i)) hpos.le, ?_⟩, ?_⟩
  · have hs : y 0 + y 1 + y 2 = 1 := (sum_three y).symm.trans hy.2
    rw [sum_three]
    dsimp only [radial]
    rw [← add_div, ← add_div]
    have hnum : y 0 - minimum y + (y 1 - minimum y) + (y 2 - minimum y) =
        1 - 3 * minimum y := by linarith
    rw [hnum, div_self hpos.ne']
  · obtain ⟨i, hi⟩ := minimum_attained y
    exact ⟨i, by simp [radial, hi]⟩

private theorem radial_fixed {y : CrossCoordinates} (hy : y ∈ stdSimplexBoundary 2) :
    radial y = y := by
  obtain ⟨i, hi⟩ := hy.2
  have hmin : minimum y = 0 :=
    le_antisymm (hi ▸ minimum_le y i) (le_min (hy.1.1 0) (le_min (hy.1.1 1) (hy.1.1 2)))
  funext j
  simp only [radial, hmin, sub_zero, mul_zero, div_one]

/-- Radial projection of the normalized tail, followed by the prescribed
horizontal slice of the actual original parameter sphere. -/
def retract_away_poles {A : AdjacentFaces} (T : Seam A) :
    C(↥(punctured A), ↥(level A T.t)) := by
  let p := parameter A.R A.subdivision
  let x (q : punctured A) : SourceSpace := (model A q.val).val
  let y (q : punctured A) : CrossCoordinates := normalizedTail (x q)
  have hx (q : punctured A) : x q ∈ stdSimplexBoundary 3 :=
    (space_eq_stdBoundary A).subset (model A q.val).property
  have h1 (q : punctured A) : x q 0 < 1 := model_lt_one A q
  have hy (q : punctured A) : y q ∈ stdSimplex ℝ (Fin 3) := normalized_mem_simplex (hx q).1 (h1 q)
  have hne (q : punctured A) : y q ≠ center := normalized_ne_center A q
  have hr (q : punctured A) : lift T.t (radial (y q)) ∈ A.R.space :=
    (space_eq_stdBoundary A).symm.subset
      (lift_mem_stdBoundary (level_pos T).le (level_lt_one T).le (radial_mem_boundary (hy q) (hne q)))
  let f (q : punctured A) : A.R.space := ⟨lift T.t (radial (y q)), hr q⟩
  have hf (q : punctured A) : p (f q) ∈ level A T.t :=
    (height_parameter A _).trans (lift_zero _ _)
  refine ⟨fun q => ⟨p (f q), hf q⟩, ?_⟩
  have hxn : Continuous x := continuous_subtype_val.comp (p.symm.continuous.comp continuous_subtype_val)
  have hxc (i : Fin 4) : Continuous (fun q : punctured A => x q i) := (continuous_apply i).comp hxn
  have hyc (i : Fin 3) : Continuous (fun q : punctured A => y q i) :=
    (hxc i.succ).div (continuous_const.sub (hxc 0)) (fun q => (sub_pos.mpr (h1 q)).ne')
  have hmc : Continuous (fun q : punctured A => minimum (y q)) :=
    (hyc 0).min ((hyc 1).min (hyc 2))
  have hden (q : punctured A) : 1 - 3 * minimum (y q) ≠ 0 := by
    linarith [minimum_lt (hy q) (hne q)]
  have hrad (i : Fin 3) : Continuous (fun q : punctured A => radial (y q) i) :=
    ((hyc i).sub hmc).div (continuous_const.sub (continuous_const.mul hmc)) hden
  have hLift : Continuous (fun q : punctured A => lift T.t (radial (y q))) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [lift_zero]
      exact continuous_const
    · simp only [lift_succ]
      exact continuous_const.mul (hrad j)
  exact (p.continuous.comp (hLift.subtype_mk hr)).subtype_mk hf

/-- Every point of the original full seam is fixed by the punctured-sphere
retraction, retaining its actual original parameter. -/
theorem retract_away_poles_fixed {A : AdjacentFaces} (T : Seam A) (q : S2)
    (hq : q ∈ level A T.t) :
    (retract_away_poles T ⟨q, level_subset_punctured T hq⟩).val = q := by
  let x := model A q
  have hheight : x.val 0 = T.t := hq
  have h0 : 0 < x.val 0 := hheight.symm ▸ level_pos T
  have h1 : x.val 0 < 1 := hheight.symm ▸ level_lt_one T
  have hx : x.val ∈ stdSimplexBoundary 3 := (space_eq_stdBoundary A).subset x.property
  have hy := normalizedTail_mem_stdBoundary hx h0 h1
  have he : lift T.t (radial (normalizedTail x.val)) = x.val := by
    rw [radial_fixed hy, ← hheight, lift_normalizedTail h1]
  let w : A.R.space := ⟨lift T.t (radial (normalizedTail x.val)), he.symm ▸ x.property⟩
  change parameter A.R A.subdivision w = q
  exact (congrArg (parameter A.R A.subdivision) (Subtype.ext he)).trans
    ((parameter A.R A.subdivision).apply_symm_apply q)

end RauzyN4.BingTargetSeamPunctures

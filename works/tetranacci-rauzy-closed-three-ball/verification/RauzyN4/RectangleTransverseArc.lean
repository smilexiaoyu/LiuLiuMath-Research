import RauzyN4.ProperArcRectangleCoordinates

/-!
An explicit proper PL crosscut of a rectangle joining boundary points
on opposite sides of its central crosscut.  The two straight pieces
meet only at the centre and intersect the original central crosscut
at exactly that point.  Endpoint values are retained.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RectangleTransverseArc

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

abbrev Plane := ℝ × ℝ
abbrev rectangle := ProperArcRectangleCoordinates.rectangle
abbrev rim := ProperArcRectangleCoordinates.rim
abbrev middle : Set Plane := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)
abbrev centre : Plane := (1 / 2, 0)

private theorem lineMap_interval (a b : Plane) (hab : a ≠ b) :
    IsPLHomeomorphOn (AffineMap.lineMap (k := ℝ) a b)
      (Icc (0 : ℝ) 1) (segment ℝ a b) := by
  have hbij : BijOn (AffineMap.lineMap (k := ℝ) a b)
      (Icc (0 : ℝ) 1) (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact (AffineMap.lineMap_injective ℝ hab).injOn.bijOn_image
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    ((isPiecewiseAffineOn_of_affine (AffineMap.lineMap a b) isOpen_univ).mono_of_isPolyhedron
      isHPolytope_Icc.isPolyhedron (subset_univ _)) hbij

private theorem lower_segment {p z : Plane} (hp : p.2 < 0)
    (hz : z ∈ segment ℝ p centre) : z.2 ≤ 0 ∧ (z.2 = 0 → z = centre) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  constructor
  · change a * p.2 + b * 0 ≤ 0
    rw [mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos ha hp.le
  · intro h
    change a * p.2 + b * 0 = 0 at h
    have ha0 : a = 0 := (mul_eq_zero.mp (by simpa only [mul_zero, add_zero] using h)).resolve_right hp.ne
    have hb1 : b = 1 := by linarith
    rw [ha0, hb1, zero_smul, one_smul, zero_add]

private theorem upper_segment {q z : Plane} (hq : 0 < q.2)
    (hz : z ∈ segment ℝ centre q) : 0 ≤ z.2 ∧ (z.2 = 0 → z = centre) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  constructor
  · change 0 ≤ a * 0 + b * q.2
    rw [mul_zero, zero_add]
    exact mul_nonneg hb hq.le
  · intro h
    change a * 0 + b * q.2 = 0 at h
    have hb0 : b = 0 := (mul_eq_zero.mp (by simpa only [mul_zero, zero_add] using h)).resolve_right hq.ne'
    have ha1 : a = 1 := by linarith
    rw [ha1, hb0, one_smul, zero_smul, add_zero]

/-- Lower-to-upper orientation.  Reversing the parameter gives the
opposite orientation without changing the literal crosscut. -/
theorem exists_lower_to_upper {p q : Plane}
    (hp : p ∈ rim) (hq : q ∈ rim) (hpneg : p.2 < 0) (hqpos : 0 < q.2) :
    ∃ (A : Set Plane) (η : ℝ → Plane),
      IsPLHomeomorphOn η (Icc (0 : ℝ) 1) A ∧ A ⊆ rectangle ∧
      η 0 = p ∧ η 1 = q ∧ η (1 / 2) = centre ∧
      A ∩ rim = {p, q} ∧ A ∩ middle = {centre} := by
  have hpP : p ∈ rectangle := ProperArcRectangleCoordinates.rim_subset_rectangle hp
  have hqP : q ∈ rectangle := ProperArcRectangleCoordinates.rim_subset_rectangle hq
  have hcInt : centre ∈ interior rectangle := by
    change (1 / 2, (0 : ℝ)) ∈ interior (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    norm_num
  have hcP : centre ∈ rectangle := interior_subset hcInt
  have hcNot : centre ∉ rim := by
    intro hcR
    exact (ProperArcRectangleCoordinates.rim_eq_frontier.subset hcR).2 hcInt
  have hconv : Convex ℝ rectangle :=
    (convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)
  have hpC : p ≠ centre := by
    intro h
    have h' := congrArg Prod.snd h
    change p.2 = 0 at h'
    exact hpneg.ne h'
  have hcQ : centre ≠ q := by
    intro h
    have h' := congrArg Prod.snd h
    change 0 = q.2 at h'
    exact hqpos.ne h'
  have hleft := lineMap_interval p centre hpC
  have hright := lineMap_interval centre q hcQ
  have hmeet : segment ℝ p centre ∩ segment ℝ centre q = {centre} := by
    ext z
    constructor
    · rintro ⟨hzL, hzR⟩
      have hL := lower_segment hpneg hzL
      have hR := upper_segment hqpos hzR
      exact hL.2 (le_antisymm hL.1 hR.1)
    · rintro rfl
      exact ⟨right_mem_segment ℝ p centre, left_mem_segment ℝ centre q⟩
  obtain ⟨η, hη, hη0, hηhalf, hη1⟩ := exists_isPLHomeomorphOn_Icc_concat
    hleft hright (by simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one])
    (by simpa only [AffineMap.lineMap_apply_one] using hmeet)
  let A := segment ℝ p centre ∪ segment ℝ centre q
  have hAP : A ⊆ rectangle := union_subset
    (hconv.segment_subset hpP hcP) (hconv.segment_subset hcP hqP)
  have hArim : A ∩ rim = {p, q} := by
    apply Subset.antisymm
    · rintro z ⟨hzA, hzR⟩
      have hzNot : z ∉ interior rectangle :=
        (ProperArcRectangleCoordinates.rim_eq_frontier.subset hzR).2
      rcases hzA with hzL | hzU
      · by_cases hzp : z = p
        · exact Or.inl hzp
        have hzc : z ≠ centre := fun heq => hcNot (heq ▸ hzR)
        exact (hzNot (hconv.openSegment_self_interior_subset_interior hpP hcInt
          (mem_openSegment_of_ne_left_right (Ne.symm hzp) hzc.symm hzL))).elim
      · by_cases hzq : z = q
        · exact Or.inr hzq
        have hzc : z ≠ centre := fun heq => hcNot (heq ▸ hzR)
        exact (hzNot (hconv.openSegment_interior_self_subset_interior hcInt hqP
          (mem_openSegment_of_ne_left_right hzc.symm (Ne.symm hzq) hzU))).elim
    · intro z hz
      rcases hz with hzp | hzq
      · rw [show z = p from hzp]
        exact ⟨Or.inl (left_mem_segment ℝ p centre), hp⟩
      · rw [show z = q from hzq]
        exact ⟨Or.inr (right_mem_segment ℝ centre q), hq⟩
  have hAmid : A ∩ middle = {centre} := by
    apply Subset.antisymm
    · rintro z ⟨hzA, hzM⟩
      have hz0 : z.2 = 0 := hzM.2
      rcases hzA with hzL | hzU
      · exact (lower_segment hpneg hzL).2 hz0
      · exact (upper_segment hqpos hzU).2 hz0
    · rintro z rfl
      exact ⟨Or.inl (right_mem_segment ℝ p centre), by norm_num⟩
  exact ⟨A, η, hη, hAP,
    by simpa only [AffineMap.lineMap_apply_zero] using hη0,
    by simpa only [AffineMap.lineMap_apply_one] using hη1,
    by simpa only [AffineMap.lineMap_apply_one] using hηhalf, hArim, hAmid⟩

theorem exists_of_opposite_heights {p q : Plane}
    (hp : p ∈ rim) (hq : q ∈ rim)
    (hop : (p.2 < 0 ∧ 0 < q.2) ∨ (q.2 < 0 ∧ 0 < p.2)) :
    ∃ (A : Set Plane) (η : ℝ → Plane),
      IsPLHomeomorphOn η (Icc (0 : ℝ) 1) A ∧ A ⊆ rectangle ∧
      η 0 = p ∧ η 1 = q ∧ η (1 / 2) = centre ∧
      A ∩ rim = {p, q} ∧ A ∩ middle = {centre} := by
  rcases hop with h | h
  · exact exists_lower_to_upper hp hq h.1 h.2
  · obtain ⟨A, η, hη, hAP, hη0, hη1, hηhalf, hArim, hAmid⟩ :=
      exists_lower_to_upper hq hp h.1 h.2
    refine ⟨A, fun t => η (1 - t), isPLHomeomorphOn_comp_one_sub hη, hAP,
      ?_, ?_, ?_, ?_, hAmid⟩
    · simpa only [sub_zero] using hη1
    · simpa only [sub_self] using hη0
    · change η (1 - 1 / 2) = centre
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hηhalf]
    · rw [hArim, pair_comm]

end RauzyN4.RectangleTransverseArc

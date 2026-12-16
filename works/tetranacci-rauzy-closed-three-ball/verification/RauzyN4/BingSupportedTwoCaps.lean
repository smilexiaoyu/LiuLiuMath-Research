import RauzyN4.BingPhysicalTransversePair
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

noncomputable section

open Set Metric
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingSupportedTwoCaps

open BingRadialSuccessor (E)
open BingTransversePrismPair (Space base cell disk faceBase face level mark face_inter_level)
open BingPhysicalTransversePair (boxCell)
open BingTransverseFiberBudget (fiber bufferedBox fiber_compact buffered_box_subset_fiber_thickening)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

private def width (p : Space) : ℝ := max |p.1.1| |p.1.2|

private def allowance (n : ℝ) (p : Space) : ℝ := max 0 (2 - (2 / n) * width p)

private def ramp (m a z : ℝ) : ℝ := a + m * (z-a)

private def lowerSlope (l s t : ℝ) : ℝ := (t-l)/(s-l)

private def upperSlope (s t u : ℝ) : ℝ := (u-t)/(u-s)

/-- The increasing linear interpolation fixing `l,u` and sending `s` to `t`,
extended by the identity on the two exterior rays. -/
def heightInterpolation (l s t u z : ℝ) : ℝ :=
  max z (min (ramp (lowerSlope l s t) l z) (ramp (upperSlope s t u) u z))

private def sweep (n l s t u : ℝ) (p : Space) : Space :=
  (p.1, min (p.2 + allowance n p) (heightInterpolation l s t u p.2))

private def unsweep (n l s t u : ℝ) (p : Space) : Space :=
  (p.1, max (p.2 - allowance n p)
    (min p.2 (max (ramp (lowerSlope l s t)⁻¹ l p.2) (ramp (upperSlope s t u)⁻¹ u p.2))))

private theorem ramp_sub (m a z : ℝ) : ramp m a z - z = (m-1)*(z-a) := by
  unfold ramp
  ring

private theorem ramp_le_iff {m : ℝ} (hm : 0 < m) (a x y : ℝ) :
    ramp m a x ≤ y ↔ x ≤ ramp m⁻¹ a y := by
  unfold ramp
  rw [inv_mul_eq_div]
  constructor
  · intro h
    have h' : m * (x - a) ≤ y - a := by linarith
    have h'' : x - a ≤ (y - a) / m := (le_div_iff₀ hm).2 (by simpa [mul_comm] using h')
    linarith
  · intro h
    have h' : x - a ≤ (y - a) / m := by linarith
    have h'' := (le_div_iff₀ hm).1 h'
    linarith [show (x - a) * m = m * (x - a) from mul_comm _ _]

private theorem le_ramp_iff {m : ℝ} (hm : 0 < m) (a x y : ℝ) :
    y ≤ ramp m a x ↔ ramp m⁻¹ a y ≤ x := by
  unfold ramp
  rw [inv_mul_eq_div]
  constructor
  · intro h
    have h' : y - a ≤ m * (x - a) := by linarith
    have h'' : (y - a) / m ≤ x - a := (div_le_iff₀ hm).2 (by simpa [mul_comm] using h')
    linarith
  · intro h
    have h' : (y - a) / m ≤ x - a := by linarith
    have h'' := (div_le_iff₀ hm).1 h'
    linarith [show (x - a) * m = m * (x - a) from mul_comm _ _]

private theorem sweep_order {n l s t u : ℝ} (hm : 0 < lowerSlope l s t)
    (hu : 0 < upperSlope s t u) (v : ℝ × ℝ) (x y : ℝ) :
    ((sweep n l s t u (v,x)).2 ≤ y ↔ x ≤ (unsweep n l s t u (v,y)).2) ∧
    (y ≤ (sweep n l s t u (v,x)).2 ↔ (unsweep n l s t u (v,y)).2 ≤ x) := by
  have hc : allowance n (v,x) = allowance n (v,y) := rfl
  constructor
  · simp only [sweep, unsweep, heightInterpolation, hc, min_le_iff, max_le_iff, le_max_iff,
      le_min_iff, ramp_le_iff hm, ramp_le_iff hu, le_sub_iff_add_le]
  · simp only [sweep, unsweep, heightInterpolation, hc, min_le_iff, max_le_iff, le_max_iff,
      le_min_iff, le_ramp_iff hm, le_ramp_iff hu, sub_le_iff_le_add]

private theorem ramp_pl {f : Space → ℝ} (hf : IsPiecewiseAffineOn f univ) (m a : ℝ) :
    IsPiecewiseAffineOn (fun p => ramp m a (f p)) univ := by
  let C := AffineMap.const ℝ ℝ a
  refine (hf.affine_comp (C + m • (AffineMap.id ℝ ℝ - C))).congr fun p _ => ?_
  simp [ramp, C, smul_eq_mul]

private theorem sweep_pl (n l s t u : ℝ) :
    IsPiecewiseAffineOn (sweep n l s t u) univ ∧
      IsPiecewiseAffineOn (unsweep n l s t u) univ := by
  have hv : IsPiecewiseAffineOn (fun p : Space => p.1) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap isOpen_univ
  have hx := hv.affine_comp (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  have hy := hv.affine_comp (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have hz : IsPiecewiseAffineOn (fun p : Space => p.2) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap isOpen_univ
  have hc (c : ℝ) : IsPiecewiseAffineOn (fun _ : Space => c) univ :=
    isPiecewiseAffineOn_of_affine (AffineMap.const ℝ Space c) isOpen_univ
  have hw : IsPiecewiseAffineOn width univ := hx.abs.max hy.abs
  have ha : IsPiecewiseAffineOn (allowance n) univ := by
    refine ((hc 0).max ((hc 2).add ((ramp_pl hw (-(2/n)) 0)))).congr fun p _ => ?_
    simp [ramp, allowance, sub_eq_add_neg]
  have hna : IsPiecewiseAffineOn (fun p => -allowance n p) univ :=
    ha.affine_comp (-AffineMap.id ℝ ℝ)
  refine ⟨hv.prod_mk ((hz.add ha).min (hz.max
    ((ramp_pl hz (lowerSlope l s t) l).min (ramp_pl hz (upperSlope s t u) u)))), ?_⟩
  refine (hv.prod_mk ((hz.add hna).max (hz.min
    ((ramp_pl hz (lowerSlope l s t)⁻¹ l).max (ramp_pl hz (upperSlope s t u)⁻¹ u))))).congr
    fun p _ => ?_
  simp [unsweep, sub_eq_add_neg]

private theorem model_sweep {n l s t u : ℝ} (hm : 0 < lowerSlope l s t)
    (hu : 0 < upperSlope s t u) :
    ∃ M : Space ≃ₜ Space, IsPLHomeomorphOn M univ univ ∧
      (∀ p, M p = sweep n l s t u p) ∧ (∀ p, M.symm p = unsweep n l s t u p) := by
  have hleft : Function.LeftInverse (unsweep n l s t u) (sweep n l s t u) := by
    rintro ⟨v, x⟩
    let y := (sweep n l s t u (v,x)).2
    have h := sweep_order (n := n) hm hu v x y
    exact Prod.ext rfl (le_antisymm (h.2.mp le_rfl) (h.1.mp le_rfl))
  have hright : Function.RightInverse (unsweep n l s t u) (sweep n l s t u) := by
    rintro ⟨v, y⟩
    let x := (unsweep n l s t u (v,y)).2
    have h := sweep_order (n := n) hm hu v x y
    exact Prod.ext rfl (le_antisymm (h.1.mpr le_rfl) (h.2.mpr le_rfl))
  let M : Space ≃ₜ Space :=
    { toFun := sweep n l s t u
      invFun := unsweep n l s t u
      left_inv := hleft
      right_inv := hright
      continuous_toFun := continuousOn_univ.mp (sweep_pl n l s t u).1.continuousOn
      continuous_invFun := continuousOn_univ.mp (sweep_pl n l s t u).2.continuousOn }
  refine ⟨M, ⟨bijOn_univ.mpr M.bijective, (sweep_pl n l s t u).1, ?_⟩,
    fun _ => rfl, fun _ => rfl⟩
  refine (sweep_pl n l s t u).2.congr fun p _ => ?_
  have hex : ∃ q ∈ (univ : Set Space), M q = p := ⟨M.symm p, mem_univ _, M.apply_symm_apply _⟩
  apply M.injective
  rw [Function.invFunOn_eq hex]
  exact (M.apply_symm_apply _).symm

private theorem sweep_fixed_of_zero {n l s t u : ℝ} {p : Space} (h : allowance n p = 0) :
    sweep n l s t u p = p := by
  unfold sweep heightInterpolation
  rw [h, add_zero, min_eq_left (le_max_left _ _)]

private theorem sweep_fixed_height {n l s t u : ℝ} {p : Space}
    (hm : 1 ≤ lowerSlope l s t) (hu : upperSlope s t u ≤ 1)
    (h : p.2 ≤ l ∨ u ≤ p.2) : sweep n l s t u p = p := by
  have hramp : min (ramp (lowerSlope l s t) l p.2) (ramp (upperSlope s t u) u p.2) ≤ p.2 := by
    rcases h with h | h
    · refine (min_le_left _ _).trans (sub_nonpos.mp ?_)
      rw [ramp_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) (sub_nonpos.mpr h)
    · refine (min_le_right _ _).trans (sub_nonpos.mp ?_)
      rw [ramp_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr h)
  have ha : 0 ≤ allowance n p := le_max_left _ _
  unfold sweep heightInterpolation
  rw [max_eq_left hramp, min_eq_right (le_add_of_nonneg_right ha)]

private theorem ramps_hit {l s t u : ℝ} (hls : l < s) (hst : s < t) (htu : t < u) :
    ramp (lowerSlope l s t) l s = t ∧ ramp (upperSlope s t u) u s = t := by
  have hlow : ramp (lowerSlope l s t) l s = t := by
    unfold ramp lowerSlope
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hls.ne')]
    ring
  have hhigh : ramp (upperSlope s t u) u s = t := by
    unfold ramp upperSlope
    rw [show s-u = -(u-s) by ring, mul_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr (hst.trans htu).ne')]
    ring
  exact ⟨hlow,hhigh⟩

private theorem interpolation_le {l s t u : ℝ} (hls : l < s) (hst : s < t) (htu : t < u)
    (hm : 1 ≤ lowerSlope l s t) (hu : upperSlope s t u ≤ 1) (z : ℝ) :
    heightInterpolation l s t u z ≤ z+(t-s) := by
  obtain ⟨hitL,hitU⟩ := ramps_hit hls hst htu
  unfold heightInterpolation
  refine max_le (le_add_of_nonneg_right (sub_nonneg.mpr hst.le)) ?_
  rcases le_total z s with h | h
  · refine (min_le_left _ _).trans ?_
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right h l) (sub_nonneg.mpr hm)
    rw [← ramp_sub _ _ z,← ramp_sub _ _ s,hitL] at hmul
    linarith
  · refine (min_le_right _ _).trans ?_
    have hmul := mul_le_mul_of_nonpos_left (sub_le_sub_right h u) (sub_nonpos.mpr hu)
    rw [← ramp_sub _ _ z,← ramp_sub _ _ s,hitU] at hmul
    linarith

private theorem one_le_allowance {n : ℝ} (hn : 0 < n) {p : Space} (hv : width p ≤ n/2) :
    1 ≤ allowance n p := by
  have hhalf : (2/n)* (n/2) = (1 : ℝ) := by
    calc
      (2/n)*(n/2) = ((2/n)*n)/2 := by ring
      _ = 1 := by rw [div_mul_cancel₀ _ hn.ne']; norm_num
  have hw := (mul_le_mul_of_nonneg_left hv (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn.le)).trans_eq hhalf
  exact (show 1 ≤ 2 - (2/n)*width p by linarith).trans
    (le_max_right _ _)

private theorem sweep_at_height {n l s t u : ℝ} (hls : l < s) (hst : s < t) (htu : t < u)
    (hgap : t-s ≤ 1) (hn : 0 < n) (v : ℝ × ℝ) (hv : width (v,s) ≤ n/2) :
    sweep n l s t u (v,s) = (v,t) := by
  obtain ⟨hlow,hhigh⟩ := ramps_hit hls hst htu
  have hc := one_le_allowance hn hv
  have hit : t ≤ s + allowance n (v,s) := by linarith
  change (v, min (s + allowance n (v,s)) (max s (min (ramp (lowerSlope l s t) l s)
    (ramp (upperSlope s t u) u s)))) = (v,t)
  rw [hlow,hhigh,min_self,max_eq_right hst.le,min_eq_right hit]

private theorem sweep_moved_axis {n l s t u z : ℝ} (hm : 1 < lowerSlope l s t)
    (hu : upperSlope s t u < 1) (hz : z ∈ Ioo l u) :
    sweep n l s t u (mark z) ≠ mark z := by
  have hlow : z < ramp (lowerSlope l s t) l z := sub_pos.mp (by
    rw [ramp_sub]; exact mul_pos (sub_pos.mpr hm) (sub_pos.mpr hz.1))
  have hhigh : z < ramp (upperSlope s t u) u z := sub_pos.mp (by
    rw [ramp_sub]; exact mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr hz.2))
  have hc : allowance n (mark z) = 2 := by simp [allowance,width,mark]
  intro h
  have hh : z < (sweep n l s t u (mark z)).2 := by
    change z < min (z+allowance n (mark z)) (max z (min _ _))
    exact lt_min (by rw [hc]; linarith)
      ((lt_min hlow hhigh).trans_le (le_max_right _ _))
  exact hh.ne (congrArg Prod.snd h).symm

private theorem image_eq_of_mem_iff {X : Type*} [TopologicalSpace X]
    (M : X ≃ₜ X) {P : Set X} (h : ∀ x, M x ∈ P ↔ x ∈ P) : M '' P = P := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (h y).mpr hy
  · intro hx
    exact ⟨M.symm x, (h _).mp (by rwa [M.apply_symm_apply]), M.apply_symm_apply _⟩

private theorem image_slice (M : Space ≃ₜ Space) (P : Set (ℝ × ℝ)) {s t : ℝ}
    (h : ∀ v ∈ P, M (v,s) = (v,t)) : M '' (P ×ˢ {s}) = P ×ˢ {t} := by
  ext x
  constructor
  · rintro ⟨⟨v,z⟩,⟨hv,hz⟩,rfl⟩
    change z = s at hz
    subst z
    rw [h v hv]
    exact ⟨hv,rfl⟩
  · obtain ⟨v,z⟩ := x
    rintro ⟨hv,hz⟩
    change z = t at hz
    subst z
    exact ⟨(v,s),⟨hv,rfl⟩,h v hv⟩

private theorem inverse_image {X : Type*} [TopologicalSpace X] (M : X ≃ₜ X)
    {A B : Set X} (h : M '' A = B) : M.symm '' B = A := by
  rw [← h, M.image_symm, M.preimage_image]

/-- The ambient map preserves both cells and their common face. Its forward and
inverse maps identify the complete transverse slices at the two prescribed heights. -/
structure Supported (G : Space ≃ₜ E) (U : Set E) (r s t : ℝ) (j : E ≃ₜ E) : Prop where
  pl : IsPLHomeomorphOn j univ univ
  fixed : EqOn j id Uᶜ
  inverse_fixed : EqOn j.symm id Uᶜ
  compact_support : ∃ K : Set E, IsCompact K ∧ K ⊆ U ∧ EqOn j id Kᶜ
  preserve_open : j '' U = U
  preserve_cells : ∀ i, j '' boxCell G i r = boxCell G i r
  preserve_face : j '' (G '' face r (1-r) (2+r)) = G '' face r (1-r) (2+r)
  disk_to : ∀ i, j '' (G '' disk i r s) = G '' disk i r t
  disk_from : ∀ i, j.symm '' (G '' disk i r t) = G '' disk i r s
  face_trace_to : j '' (G '' (face r (1-r) (2+r) ∩ level s)) =
    G '' (face r (1-r) (2+r) ∩ level t)
  face_trace_from : j.symm '' (G '' (face r (1-r) (2+r) ∩ level t)) =
    G '' (face r (1-r) (2+r) ∩ level s)
  mark_to : j (G (mark s)) = G (mark t)
  mark_from : j.symm (G (mark t)) = G (mark s)
  moved_on_axis : ∀ z ∈ Ioo (1-r) (2+r), j (G (mark z)) ≠ G (mark z)
  product_inside : ∀ p : Space, p.1 ∈ closedBall (0 : ℝ × ℝ) r →
    j (G p) = G (p.1, heightInterpolation (1-r) s t (2+r) p.2)
  model_displacement : ∀ p : Space, (G.symm (j (G p))).2 ∈ Icc p.2 (p.2+1)

/-- Taper the vertical motion outside the two cells. The same positive upper
bound on the width works for every pair of heights between one and two. -/
theorem exists_supported_two_caps (G : Space ≃ₜ E) (pG : IsPLHomeomorphOn G univ univ)
    {U : Set E} (hU : IsOpen U) (haxis : G '' fiber 1 2 ⊆ U) :
    ∃ w > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) w, ∀ s t : ℝ, 1 ≤ s → s < t → t ≤ 2 →
      ∃ j : E ≃ₜ E, Supported G U r s t j := by
  obtain ⟨δ,hδ,hbox⟩ := (fiber_compact 1 2).exists_thickening_subset_open
    (hU.preimage G.continuous) (fun p hp => haxis (mem_image_of_mem G hp))
  let n := δ/2
  have hn : 0 < n := half_pos hδ
  have hnδ : n < δ := half_lt_self hδ
  have boxU : bufferedBox n 1 2 ⊆ G ⁻¹' U :=
    (buffered_box_subset_fiber_thickening (by norm_num : (1 : ℝ) ≤ 2) hn.le hnδ).trans hbox
  refine ⟨n/2, half_pos hn, ?_⟩
  intro r hr s t hs hst ht
  let l := 1-r
  let u := 2+r
  have hls : l < s := by dsimp [l]; linarith [hr.1]
  have htu : t < u := by dsimp [u]; linarith [hr.1]
  have hgap : t-s ≤ 1 := by linarith
  have hlow : 1 < lowerSlope l s t := by
    rw [lowerSlope,lt_div_iff₀ (sub_pos.mpr hls)]
    linarith
  have hu0 : 0 < upperSlope s t u := div_pos (sub_pos.mpr htu) (sub_pos.mpr (hst.trans htu))
  have hhigh : upperSlope s t u < 1 := by
    rw [upperSlope,div_lt_iff₀ (sub_pos.mpr (hst.trans htu))]
    linarith
  have hm0 : 0 < lowerSlope l s t := (zero_lt_one' ℝ).trans hlow
  obtain ⟨M,pM,hM,hMi⟩ := model_sweep (n := n) hm0 hu0
  have fixedHeight (p : Space) (h : p.2 ≤ l ∨ u ≤ p.2) : M p = p :=
    (hM _).trans (sweep_fixed_height hlow.le hhigh.le h)
  have fixedBox : EqOn M id (bufferedBox n 1 2)ᶜ := by
    intro p hp
    by_cases hw : width p ≤ n
    · have hbase : p.1 ∈ closedBall (0 : ℝ × ℝ) n := by
        apply mem_closedBall_zero_iff.mpr
        simpa only [Prod.norm_def,Real.norm_eq_abs,width] using hw
      have hz : ¬ (1-n ≤ p.2 ∧ p.2 ≤ 2+n) := fun hz => hp ⟨hbase,hz⟩
      have hrn : r < n := hr.2.trans (half_lt_self hn)
      rcases not_and_or.mp hz with h | h
      · apply fixedHeight p (Or.inl _)
        dsimp [l]; linarith [lt_of_not_ge h]
      · apply fixedHeight p (Or.inr _)
        dsimp [u]; linarith [lt_of_not_ge h]
    · have hmul := mul_le_mul_of_nonneg_left (le_of_not_ge hw)
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn.le)
      have ha : allowance n p = 0 := by
        rw [div_mul_cancel₀ _ hn.ne'] at hmul
        exact max_eq_left (by linarith)
      exact (hM _).trans (sweep_fixed_of_zero ha)
  have fstM (p : Space) : (M p).1 = p.1 := by rw [hM]; rfl
  have bandM (p : Space) : (M p).2 ∈ Icc l u ↔ p.2 ∈ Icc l u := by
    obtain ⟨v,z⟩ := p
    have fl : M (v,l) = (v,l) := fixedHeight _ (Or.inl le_rfl)
    have fu : M (v,u) = (v,u) := fixedHeight _ (Or.inr le_rfl)
    have il : unsweep n l s t u (v,l) = (v,l) := (hMi _).symm.trans
      (M.symm_apply_eq.mpr fl.symm)
    have iu : unsweep n l s t u (v,u) = (v,u) := (hMi _).symm.trans
      (M.symm_apply_eq.mpr fu.symm)
    have lo := (sweep_order (n := n) hm0 hu0 v z l).2
    have hi := (sweep_order (n := n) hm0 hu0 v z u).1
    rw [il, ← hM (v,z)] at lo
    rw [iu, ← hM (v,z)] at hi
    exact and_congr lo hi
  have stripM (P : Set (ℝ × ℝ)) : M '' (P ×ˢ Icc l u) = P ×ˢ Icc l u :=
    image_eq_of_mem_iff M fun p => by
      change ((M p).1 ∈ P ∧ (M p).2 ∈ Icc l u) ↔ (p.1 ∈ P ∧ p.2 ∈ Icc l u)
      rw [fstM p,bandM p]
  have sweepHit (v : ℝ × ℝ) (hv : width (v,s) ≤ n/2) : M (v,s) = (v,t) :=
    (hM _).trans (sweep_at_height hls hst htu hgap hn v hv)
  have baseWidth (i : Bool) (v : ℝ × ℝ) (hv : v ∈ base i r) : width (v,s) ≤ n/2 := by
    have hsz : s ∈ Icc (1-r) (2+r) := ⟨hls.le,(hst.trans htu).le⟩
    have hv' := (BingPhysicalTransversePair.cell_in_box i hr.1.le
      (show (v,s) ∈ cell i r (1-r) (2+r) from ⟨hv,hsz⟩)).1
    have hw := mem_closedBall_zero_iff.mp hv'
    exact (show width (v,s) ≤ r by simpa only [Prod.norm_def,Real.norm_eq_abs,width] using hw).trans hr.2.le
  have faceWidth (v : ℝ × ℝ) (hv : v ∈ faceBase r) : width (v,s) ≤ n/2 := by
    have hsz : s ∈ Icc l u := ⟨hls.le,(hst.trans htu).le⟩
    exact baseWidth false v (BingTransversePrismPair.face_subset_cell false hr.1
      (show (v,s) ∈ face r l u from ⟨hv,hsz⟩)).1
  let j : E ≃ₜ E := (G.symm.trans M).trans G
  have pj : IsPLHomeomorphOn j univ univ := ((pG.homeomorph_symm).trans pM).trans pG
  have jG (p : Space) : j (G p) = G (M p) := by
    change G (M (G.symm (G p))) = G (M p)
    rw [G.symm_apply_apply]
  have jImage (P : Set Space) : j '' (G '' P) = G '' (M '' P) := by
    rw [← image_comp,← image_comp]
    exact congrArg (fun f : Space → E => f '' P) (funext jG)
  let K := G '' bufferedBox n 1 2
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod isCompact_Icc).image G.continuous
  have hKU : K ⊆ U := by rintro _ ⟨p,hp,rfl⟩; exact boxU hp
  have fixedK : EqOn j id Kᶜ := by
    intro x hx
    have hv := fixedBox (x := G.symm x) (fun h => hx ⟨G.symm x,h,G.apply_symm_apply x⟩)
    change G (M (G.symm x)) = x
    simpa only [id_eq,G.apply_symm_apply] using congrArg G hv
  have fixedU : EqOn j id Uᶜ := fixedK.mono (compl_subset_compl.mpr hKU)
  have invU : EqOn j.symm id Uᶜ := by
    intro x hx
    exact j.symm_apply_eq.mpr (fixedU hx).symm
  have keepU : j '' U = U := by
    have h := fixedU.image_eq_self
    rw [j.image_compl] at h
    exact compl_inj_iff.mp h
  have moveDisk (i : Bool) : j '' (G '' disk i r s) = G '' disk i r t := by
    rw [jImage]
    exact congrArg (Set.image G) (image_slice M (base i r) (fun v hv => sweepHit v (baseWidth i v hv)))
  have moveTrace : j '' (G '' (face r l u ∩ level s)) = G '' (face r l u ∩ level t) := by
    rw [face_inter_level (show s ∈ Icc l u from ⟨hls.le,(hst.trans htu).le⟩),
      face_inter_level (show t ∈ Icc l u from ⟨(hls.trans hst).le,htu.le⟩),jImage]
    exact congrArg (Set.image G) (image_slice M (faceBase r) (fun v hv => sweepHit v (faceWidth v hv)))
  have moveMark : j (G (mark s)) = G (mark t) := (jG _).trans
    (congrArg G (sweepHit (0,0) (by simpa [width] using (half_pos hn).le)))
  refine ⟨j,⟨pj,fixedU,invU,⟨K,hK,hKU,fixedK⟩,keepU,?_,?_,moveDisk,
    fun i => inverse_image j (moveDisk i),moveTrace,inverse_image j moveTrace,moveMark,
    j.symm_apply_eq.mpr moveMark.symm,?_,?_,?_⟩⟩
  · intro i
    rw [boxCell,jImage]
    exact congrArg (Set.image G) (stripM (base i r))
  · rw [jImage]
    exact congrArg (Set.image G) (stripM (faceBase r))
  · intro z hz eq
    have he := G.injective ((jG _).symm.trans eq)
    rw [hM] at he
    exact sweep_moved_axis hlow hhigh hz he
  · intro p hp
    have hw := mem_closedBall_zero_iff.mp hp
    have hpw : width p ≤ r := by simpa only [Prod.norm_def,Real.norm_eq_abs,width] using hw
    have ha := one_le_allowance hn (hpw.trans hr.2.le)
    have hh := (interpolation_le hls hst htu hlow.le hhigh.le p.2).trans
      (add_le_add_right (hgap.trans ha) p.2)
    rw [jG,hM,sweep,min_eq_right hh]
  · intro p
    rw [jG,G.symm_apply_apply,hM]
    change p.2 ≤ min (p.2 + allowance n p) (heightInterpolation l s t u p.2) ∧
      min (p.2 + allowance n p) (heightInterpolation l s t u p.2) ≤ p.2 + 1
    exact ⟨le_min (le_add_of_nonneg_right (le_max_left _ _)) (le_max_left _ _),
      (min_le_right _ _).trans ((interpolation_le hls hst htu hlow.le hhigh.le p.2).trans
        (add_le_add_right hgap p.2))⟩

end RauzyN4.BingSupportedTwoCaps

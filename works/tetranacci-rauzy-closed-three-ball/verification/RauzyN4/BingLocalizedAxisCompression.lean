import RauzyN4.BingTransverseCube
import RauzyN4.BingTransverseFiberBudget
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
import Mathlib.Topology.MetricSpace.Thickening

/-! Stretch a short initial segment of a marked transverse axis to the entire axis.
The correction is ambient PL and is supported in a narrow tube past the source
sphere. Its inverse therefore compresses the entire physical axis at once. -/

noncomputable section
open Set Metric Filter Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingLocalizedAxisCompression
open BingTransverseCube (E Space coords cube top)
open BingTransverseFiberBudget (fiber)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

private def pole (t : ℝ) : Space := ((0, 0), t)

private def width (p : Space) : ℝ := max |p.1.1| |p.1.2|

private def tube (r L : ℝ) : Set Space :=
  {p | width p < r ∧ p.2 ∈ Ioo (1 : ℝ) L}

private def ramp (m p z : ℝ) : ℝ := p + m * (z - p)

private def lowerSlope (a : ℝ) : ℝ := 1 / (a - 1)
private def upperSlope (a L : ℝ) : ℝ := (L - 2) / (L - a)

private def allowance (a r : ℝ) (v : Space) : ℝ :=
  max 0 (2 - a - ((2 - a) / r) * width v)

private def stretch (a r L : ℝ) (v : Space) : Space :=
  (v.1, min (v.2 + allowance a r v)
    (max v.2 (min (ramp (lowerSlope a) 1 v.2) (ramp (upperSlope a L) L v.2))))

private def unstretch (a r L : ℝ) (v : Space) : Space :=
  (v.1, max (v.2 - allowance a r v)
    (min v.2 (max (ramp (lowerSlope a)⁻¹ 1 v.2) (ramp (upperSlope a L)⁻¹ L v.2))))

private theorem ramp_le_iff {m : ℝ} (hm : 0 < m) (p x y : ℝ) :
    ramp m p x ≤ y ↔ x ≤ ramp m⁻¹ p y := by
  unfold ramp
  rw [inv_mul_eq_div]
  constructor
  · intro h
    have h' : m * (x - p) ≤ y - p := by linarith
    have h'' : x - p ≤ (y - p) / m := (le_div_iff₀ hm).2 (by simpa [mul_comm] using h')
    linarith
  · intro h
    have h' : x - p ≤ (y - p) / m := by linarith
    have h'' := (le_div_iff₀ hm).1 h'
    linarith [show (x - p) * m = m * (x - p) from mul_comm _ _]

private theorem le_ramp_iff {m : ℝ} (hm : 0 < m) (p x y : ℝ) :
    y ≤ ramp m p x ↔ ramp m⁻¹ p y ≤ x := by
  unfold ramp
  rw [inv_mul_eq_div]
  constructor
  · intro h
    have h' : y - p ≤ m * (x - p) := by linarith
    have h'' : (y - p) / m ≤ x - p := (div_le_iff₀ hm).2 (by simpa [mul_comm] using h')
    linarith
  · intro h
    have h' : (y - p) / m ≤ x - p := by linarith
    have h'' := (div_le_iff₀ hm).1 h'
    linarith [show (x - p) * m = m * (x - p) from mul_comm _ _]

private theorem stretch_order {a r L : ℝ} (hm : 0 < lowerSlope a)
    (hn : 0 < upperSlope a L) (v : ℝ × ℝ) (x y : ℝ) :
    ((stretch a r L (v, x)).2 ≤ y ↔ x ≤ (unstretch a r L (v, y)).2) ∧
    (y ≤ (stretch a r L (v, x)).2 ↔ (unstretch a r L (v, y)).2 ≤ x) := by
  have hc : allowance a r (v, x) = allowance a r (v, y) := rfl
  constructor
  · simp only [stretch, unstretch, hc, min_le_iff, max_le_iff, le_max_iff,
      le_min_iff, ramp_le_iff hm, ramp_le_iff hn, le_sub_iff_add_le]
  · simp only [stretch, unstretch, hc, min_le_iff, max_le_iff, le_max_iff,
      le_min_iff, le_ramp_iff hm, le_ramp_iff hn, sub_le_iff_le_add]

private theorem isPiecewiseAffineOn_ramp {f : Space → ℝ}
    (hf : IsPiecewiseAffineOn f univ) (m p : ℝ) :
    IsPiecewiseAffineOn (fun v => ramp m p (f v)) univ := by
  let C := AffineMap.const ℝ ℝ p
  refine (hf.affine_comp (C + m • (AffineMap.id ℝ ℝ - C))).congr fun v _ => ?_
  simp [ramp, C, smul_eq_mul]

private theorem stretch_pl (a r L : ℝ) :
    IsPiecewiseAffineOn (stretch a r L) univ ∧
      IsPiecewiseAffineOn (unstretch a r L) univ := by
  have hxy : IsPiecewiseAffineOn (fun v : Space => v.1) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap isOpen_univ
  have hx : IsPiecewiseAffineOn (fun v : Space => v.1.1) univ :=
    hxy.affine_comp (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  have hy : IsPiecewiseAffineOn (fun v : Space => v.1.2) univ :=
    hxy.affine_comp (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have hz : IsPiecewiseAffineOn (fun v : Space => v.2) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap isOpen_univ
  have hc (c : ℝ) : IsPiecewiseAffineOn (fun _ : Space => c) univ :=
    isPiecewiseAffineOn_of_affine (AffineMap.const ℝ Space c) isOpen_univ
  have hw : IsPiecewiseAffineOn width univ := hx.abs.max hy.abs
  have hscaled : IsPiecewiseAffineOn (fun v => -((2 - a) / r) * width v) univ := by
    refine (isPiecewiseAffineOn_ramp hw (-((2 - a) / r)) 0).congr fun v _ => ?_
    simp [ramp]
  have ha : IsPiecewiseAffineOn (allowance a r) univ := by
    refine ((hc 0).max ((hc (2 - a)).add hscaled)).congr fun v _ => ?_
    simp [allowance, sub_eq_add_neg]
  have hna : IsPiecewiseAffineOn (fun v => -allowance a r v) univ :=
    ha.affine_comp (-AffineMap.id ℝ ℝ)
  refine ⟨?_, ?_⟩
  · exact hxy.prod_mk ((hz.add ha).min
      (hz.max ((isPiecewiseAffineOn_ramp hz (lowerSlope a) 1).min
        (isPiecewiseAffineOn_ramp hz (upperSlope a L) L))))
  · refine (hxy.prod_mk ((hz.add hna).max
      (hz.min ((isPiecewiseAffineOn_ramp hz (lowerSlope a)⁻¹ 1).max
        (isPiecewiseAffineOn_ramp hz (upperSlope a L)⁻¹ L))))).congr fun v _ => ?_
    simp [unstretch, sub_eq_add_neg]

private theorem model_stretch {a r L : ℝ} (ha : 1 < a) (ha' : a < 2) (hL : 2 < L) :
    ∃ h : Space ≃ₜ Space, IsPLHomeomorphOn h univ univ ∧
      (∀ v, h v = stretch a r L v) := by
  have hm : 0 < lowerSlope a := one_div_pos.mpr (sub_pos.mpr ha)
  have hn : 0 < upperSlope a L := div_pos (sub_pos.mpr hL) (sub_pos.mpr (ha'.trans hL))
  have hleft : Function.LeftInverse (unstretch a r L) (stretch a r L) := by
    rintro ⟨v, x⟩
    let y := (stretch a r L (v, x)).2
    have h := stretch_order (r := r) hm hn v x y
    exact Prod.ext rfl (le_antisymm (h.2.mp le_rfl) (h.1.mp le_rfl))
  have hright : Function.RightInverse (unstretch a r L) (stretch a r L) := by
    rintro ⟨v, y⟩
    let x := (unstretch a r L (v, y)).2
    have h := stretch_order (r := r) hm hn v x y
    exact Prod.ext rfl (le_antisymm (h.1.mpr le_rfl) (h.2.mpr le_rfl))
  let h : Space ≃ₜ Space :=
    { toFun := stretch a r L
      invFun := unstretch a r L
      left_inv := hleft
      right_inv := hright
      continuous_toFun := continuousOn_univ.mp (stretch_pl a r L).1.continuousOn
      continuous_invFun := continuousOn_univ.mp (stretch_pl a r L).2.continuousOn }
  refine ⟨h, ⟨bijOn_univ.mpr h.bijective, (stretch_pl a r L).1, ?_⟩, fun _ => rfl⟩
  refine (stretch_pl a r L).2.congr fun v _ => ?_
  have hex : ∃ w ∈ (univ : Set Space), h w = v := ⟨h.symm v, mem_univ _, h.apply_symm_apply _⟩
  apply h.injective
  rw [Function.invFunOn_eq hex]
  exact (h.apply_symm_apply _).symm

private theorem stretch_fixed {a r L : ℝ} (ha : 1 < a) (ha' : a < 2)
    (hr : 0 < r) (hL : 2 < L) : EqOn (stretch a r L) id (tube r L)ᶜ := by
  intro v hv
  have hc : 0 ≤ allowance a r v := le_max_left _ _
  have hz (h : min (ramp (lowerSlope a) 1 v.2) (ramp (upperSlope a L) L v.2) ≤ v.2) :
      stretch a r L v = v := by
    unfold stretch
    rw [max_eq_left h, min_eq_right (le_add_of_nonneg_right hc)]
  by_cases hw : width v < r
  · have hvt : ¬ v.2 ∈ Ioo (1 : ℝ) L := fun h => hv ⟨hw, h⟩
    simp only [mem_Ioo, not_and_or, not_lt] at hvt
    rcases hvt with hv1 | hvL
    · apply hz ((min_le_left _ _).trans ?_)
      have hm : 1 ≤ lowerSlope a := by
        rw [lowerSlope, le_div_iff₀ (sub_pos.mpr ha)]
        linarith
      unfold ramp
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm)
        (sub_nonpos.mpr hv1)]
    · apply hz ((min_le_right _ _).trans ?_)
      have hn : upperSlope a L ≤ 1 := by
        rw [upperSlope, div_le_iff₀ (sub_pos.mpr (ha'.trans hL))]
        linarith
      unfold ramp
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn)
        (sub_nonneg.mpr hvL)]
  · have hdiv : 0 ≤ (2 - a) / r := div_nonneg (sub_nonneg.mpr ha'.le) hr.le
    have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hw) hdiv
    have hmul : (2 - a) / r * r = 2 - a := div_mul_cancel₀ _ hr.ne'
    have ha0 : allowance a r v = 0 := by
      unfold allowance
      rw [max_eq_left]
      linarith
    unfold stretch
    rw [ha0, add_zero, min_eq_left (le_max_left _ _)]
    rfl

private theorem stretch_pole {a r L : ℝ} (ha : 1 < a) (ha' : a < 2)
    (hL : 2 < L) : stretch a r L (pole a) = pole 2 := by
  have h₁ : ramp (lowerSlope a) 1 a = 2 := by
    unfold ramp lowerSlope
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ha.ne')]
    norm_num
  have h₂ : ramp (upperSlope a L) L a = 2 := by
    unfold ramp upperSlope
    have he : a - L = -(L - a) := by ring
    rw [he, mul_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr (ha'.trans hL).ne')]
    ring
  have hc : allowance a r (pole a) = 2 - a := by
    simp [allowance, pole, width, max_eq_right (sub_nonneg.mpr ha'.le)]
  unfold stretch
  change ((0, 0), min (a + allowance a r (pole a))
    (max a (min (ramp (lowerSlope a) 1 a) (ramp (upperSlope a L) L a)))) = pole 2
  rw [h₁, h₂, hc, min_self, max_eq_right ha'.le]
  exact Prod.ext rfl (by dsimp [pole]; rw [show a + (2 - a) = 2 by ring, min_self])

private theorem stretch_axis_image {a r L : ℝ} (ha : 1 < a) (ha' : a < 2)
    (hr : 0 < r) (hL : 2 < L) (h : Space ≃ₜ Space)
    (hh : ∀ v, h v = stretch a r L v) :
    h '' (pole '' Icc 1 a) = pole '' Icc 1 2 := by
  have h1 : h (pole 1) = pole 1 := by
    rw [hh]
    apply stretch_fixed ha ha' hr hL
    simp [tube, pole]
  have h2 : h (pole a) = pole 2 := (hh _).trans (stretch_pole ha ha' hL)
  let f : ℝ → ℝ := fun z => (h (pole z)).2
  have hpole (z : ℝ) : h (pole z) = pole (f z) := by
    exact Prod.ext (by rw [hh]; rfl) rfl
  have hf1 : f 1 = 1 := congrArg Prod.snd h1
  have hf2 : f a = 2 := congrArg Prod.snd h2
  have hmono : Monotone f := by
    intro x y hxy
    have hm : 0 < lowerSlope a := one_div_pos.mpr (sub_pos.mpr ha)
    have hn : 0 < upperSlope a L := div_pos (sub_pos.mpr hL) (sub_pos.mpr (ha'.trans hL))
    have ramp_mono (m p : ℝ) (hmp : 0 ≤ m) : ramp m p x ≤ ramp m p y :=
      add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy p) hmp) p
    change (h (pole x)).2 ≤ (h (pole y)).2
    rw [hh (pole x), hh (pole y)]
    change min (x + allowance a r (pole x))
      (max x (min (ramp (lowerSlope a) 1 x) (ramp (upperSlope a L) L x))) ≤
      min (y + allowance a r (pole x))
        (max y (min (ramp (lowerSlope a) 1 y) (ramp (upperSlope a L) L y)))
    exact min_le_min (add_le_add_left hxy _)
      (max_le_max hxy (min_le_min (ramp_mono _ _ hm.le) (ramp_mono _ _ hn.le)))
  ext v
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨f z, ⟨?_, ?_⟩, (hpole z).symm⟩
    · simpa only [hf1] using hmono hz.1
    · simpa only [hf2] using hmono hz.2
  · rintro ⟨z, hz, rfl⟩
    have hpc : Continuous pole := by unfold pole; fun_prop
    have hc : Continuous f := continuous_snd.comp (h.continuous.comp hpc)
    have hz' : z ∈ Icc (f 1) (f a) := by rwa [hf1, hf2]
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc ha.le hc.continuousOn hz'
    exact ⟨pole t, ⟨t, ht, rfl⟩, (hpole t).trans (congrArg pole htz)⟩

/-- The physical axis in a prescribed normalized chart. -/
def axis (g : E ≃ₜ E) (a : ℝ) : Set E :=
  (g.symm ∘ top) '' Icc 1 a

private theorem pl_symm {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    (f : M ≃ₜ N) (hf : IsPLHomeomorphOn f univ univ) :
    IsPLHomeomorphOn f.symm univ univ := by
  have h (v : N) : Function.invFunOn f univ v = f.symm v := by
    apply f.injective
    rw [Function.invFunOn_eq ⟨f.symm v, mem_univ _, f.apply_symm_apply _⟩,
      f.apply_symm_apply]
  refine ⟨bijOn_univ.mpr f.symm.bijective, hf.2.2.congr (fun v _ => (h v).symm), ?_⟩
  refine hf.2.1.congr fun x _ => ?_
  apply f.symm.injective
  rw [Function.invFunOn_eq ⟨f x, mem_univ _, f.symm_apply_apply _⟩, f.symm_apply_apply]

private theorem narrow_axis_tube {U : Set Space} (ho : IsOpen U)
    (hU : pole '' Icc 1 2 ⊆ U) :
    ∃ r L : ℝ, 0 < r ∧ 2 < L ∧ tube r L ⊆ U := by
  have hc : Continuous pole := by unfold pole; fun_prop
  obtain ⟨δ, hδ, hth⟩ := (isCompact_Icc.image hc).exists_thickening_subset_open ho hU
  let r := δ / 2
  let L := 2 + r
  have hr : 0 < r := half_pos hδ
  refine ⟨r, L, hr, by dsimp [L]; linarith, ?_⟩
  intro p hp
  apply hth
  have hw : width p < r := hp.1
  have hl : 1 < p.2 := hp.2.1
  have hu : p.2 < 2 + r := hp.2.2
  apply Metric.mem_thickening_iff.mpr
  refine ⟨pole (min p.2 2), mem_image_of_mem _ ⟨le_min hl.le (by norm_num), min_le_right _ _⟩, ?_⟩
  simp only [pole, Prod.dist_eq, Real.dist_eq, sub_zero]
  apply max_lt (hw.trans (by dsimp [r]; linarith))
  rcases le_or_gt p.2 2 with h | h
  · rw [min_eq_left h, sub_self, abs_zero]
    exact hδ
  · rw [min_eq_right h.le, abs_of_nonneg (sub_nonneg.mpr h.le)]
    dsimp [r] at hu
    linarith

private theorem pole_image_eq_fiber {s t : ℝ} : pole '' Icc s t = fiber s t := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨rfl, hu⟩
  · rintro ⟨hp, ht⟩
    exact ⟨p.2, ht, Prod.ext (show (0 : ℝ × ℝ) = p.1 from (mem_singleton_iff.mp hp).symm) rfl⟩

/-- Compress the whole axis for any ambient PL tube chart. The source need
only lie at or below the initial height in the local working neighborhood. -/
theorem exists_compressed_tube_axis {T X W : Set E} (c : Space ≃ₜ E) (H : E ≃ₜ E)
    (pc : IsPLHomeomorphOn c univ univ)
    (hW : IsOpen W) (hX : IsClosed X) (hAxis : c '' fiber 1 2 ⊆ W \ X)
    (lower : ∀ x ∈ T ∩ W, (c.symm x).2 ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      EqOn h id ((T ∪ X) ∪ Wᶜ) ∧ EqOn h.symm id ((T ∪ X) ∪ Wᶜ) ∧
      (H.trans h).symm '' (c '' fiber 1 2) ⊆ ball (H.symm (c (0, 1))) ε := by
  have ho : IsOpen (c ⁻¹' (W \ X)) := (hW.sdiff hX).preimage c.continuous
  have hfiber : pole '' Icc (1 : ℝ) 2 = fiber 1 2 := pole_image_eq_fiber
  have hU : pole '' Icc 1 2 ⊆ c ⁻¹' (W \ X) := by
    intro v hv
    exact hAxis (mem_image_of_mem c (hfiber.subset hv))
  obtain ⟨r, L, hr, hL, hTube⟩ := narrow_axis_tube ho hU
  let f : ℝ → E := fun t => H.symm (c (pole t))
  have hpole : Continuous pole := by unfold pole; fun_prop
  have hf : Continuous f := H.symm.continuous.comp (c.continuous.comp hpole)
  have hnb : f ⁻¹' ball (f 1) ε ∈ 𝓝 (1 : ℝ) :=
    hf.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnb
  let a := 1 + min (δ / 2) (1 / 2)
  have ha : 1 < a := by
    dsimp [a]
    linarith [lt_min (half_pos hδ) (show (0 : ℝ) < 1 / 2 by norm_num)]
  have ha' : a < 2 := by dsimp [a]; linarith [min_le_right (δ / 2) (1 / 2)]
  have hsmall (t : ℝ) (ht : t ∈ Icc 1 a) : f t ∈ ball (f 1) ε := by
    apply hsub
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have ht' := ht.2
    dsimp [a] at ht'
    linarith [min_le_left (δ / 2) (1 / 2)]
  obtain ⟨m, pm, hm⟩ := model_stretch (r := r) ha ha' hL
  let h : E ≃ₜ E := (c.symm.trans m).trans c
  have ph : IsPLHomeomorphOn h univ univ := ((pl_symm c pc).trans pm).trans pc
  have hfix (x : E) (hx : c.symm x ∉ tube r L) : h x = x := by
    change c (m (c.symm x)) = x
    have hf : m (c.symm x) = c.symm x :=
      (hm _).trans (stretch_fixed ha ha' hr hL hx)
    exact (congrArg c hf).trans (c.apply_symm_apply _)
  have fixed : EqOn h id ((T ∪ X) ∪ Wᶜ) := by
    rintro x ((hx | hx) | hx)
    · apply hfix
      intro hn
      have hh : c (c.symm x) ∈ W \ X := hTube hn
      have hxW : x ∈ W := by simpa only [c.apply_symm_apply] using hh.1
      have hz : 1 < (c.symm x).2 := hn.2.1
      exact hz.not_ge (lower x ⟨hx, hxW⟩)
    · apply hfix
      intro hn
      have hh : c (c.symm x) ∈ W \ X := hTube hn
      exact hh.2 (by simpa only [c.apply_symm_apply] using hx)
    · apply hfix
      intro hn
      have hh : c (c.symm x) ∈ W \ X := hTube hn
      exact hx (by simpa only [c.apply_symm_apply] using hh.1)
  have hinv : EqOn h.symm id ((T ∪ X) ∪ Wᶜ) := by
    intro x hx
    apply h.injective
    rw [h.apply_symm_apply]
    exact (fixed hx).symm
  refine ⟨h, ph, fixed, hinv, ?_⟩
  have hc : h ∘ c = c ∘ m := by
    funext v
    change c (m (c.symm (c v))) = c (m v)
    rw [c.symm_apply_apply]
  have haxis : h '' (c '' (pole '' Icc 1 a)) = c '' fiber 1 2 := by
    calc
      h '' (c '' (pole '' Icc 1 a)) = (h ∘ c) '' (pole '' Icc 1 a) := by rw [image_comp]
      _ = c '' (m '' (pole '' Icc 1 a)) := by rw [hc, image_comp]
      _ = c '' fiber 1 2 := by rw [stretch_axis_image ha ha' hr hL m hm, hfiber]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, rfl⟩ := haxis.symm.subset hy
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hv
  change H.symm (h.symm (h (c (pole t)))) ∈ ball (f 1) ε
  rw [h.symm_apply_apply]
  exact hsmall t ht

/-- An isolated initial hit and a flat germ there give an open tube whose
positive-height part misses the entire closed source. No condition is placed
on the source away from the axis. -/
theorem exists_compressed_tube_axis_of_flat_germ {T X W : Set E}
    (c : Space ≃ₜ E) (H : E ≃ₜ E) (pc : IsPLHomeomorphOn c univ univ)
    (hT : IsClosed T) (hW : IsOpen W) (hX : IsClosed X)
    (hAxis : c '' fiber 1 2 ⊆ W \ X)
    (hit : ∀ p ∈ fiber 1 2, c p ∈ T → p = (0, 1))
    {O : Set Space} (hO : IsOpen O) (markO : (0, 1) ∈ O)
    (flat : ∀ p ∈ O, c p ∈ T → p.2 ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      EqOn h id ((T ∪ X) ∪ Wᶜ) ∧ EqOn h.symm id ((T ∪ X) ∪ Wᶜ) ∧
      (H.trans h).symm '' (c '' fiber 1 2) ⊆ ball (H.symm (c (0, 1))) ε := by
  let U := W ∩ (c '' O ∪ Tᶜ)
  have hU : IsOpen U := hW.inter ((c.isOpenMap O hO).union hT.isOpen_compl)
  have axisU : c '' fiber 1 2 ⊆ U \ X := by
    rintro _ ⟨p, hp, rfl⟩
    have hWX := hAxis (mem_image_of_mem c hp)
    refine ⟨⟨hWX.1, ?_⟩, hWX.2⟩
    by_cases h : c p ∈ T
    · exact Or.inl (mem_image_of_mem c ((hit p hp h).symm ▸ markO))
    · exact Or.inr h
  have low (x : E) (hx : x ∈ T ∩ U) : (c.symm x).2 ≤ 1 := by
    rcases hx with ⟨hxT, _, hxO | hn⟩
    · obtain ⟨p, hp, rfl⟩ := hxO
      rw [c.symm_apply_apply]
      exact flat p hp hxT
    · exact (hn hxT).elim
  obtain ⟨h, ph, fixed, inv, budget⟩ := exists_compressed_tube_axis c H pc hU hX axisU low hε
  have hsub : ((T ∪ X) ∪ Wᶜ) ⊆ ((T ∪ X) ∪ Uᶜ) :=
    union_subset_union_right _ (compl_subset_compl.mpr inter_subset_left)
  exact ⟨h, ph, fixed.mono hsub, inv.mono hsub, budget⟩

/-- Specialization to the marked nested cube chart. -/
theorem exists_compressed_axis {T X W : Set E} (g H : E ≃ₜ E)
    (pg : IsPLHomeomorphOn g univ univ) (hT : g '' T ⊆ cube 1)
    (hW : IsOpen W) (hX : IsClosed X) (hAxis : axis g 2 ⊆ W \ X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      EqOn h id ((T ∪ X) ∪ Wᶜ) ∧ EqOn h.symm id ((T ∪ X) ∪ Wᶜ) ∧
      (H.trans h).symm '' axis g 2 ⊆ ball (H.symm (g.symm (top 1))) ε := by
  let c : Space ≃ₜ E := coords.toHomeomorph.trans g.symm
  have pc : IsPLHomeomorphOn c univ univ := BingTransverseCube.coords_pl.trans (pl_symm g pg)
  have eq : axis g 2 = c '' fiber 1 2 := by
    rw [← pole_image_eq_fiber, image_image]
    rfl
  have low (x : E) (hx : x ∈ T ∩ W) : (c.symm x).2 ≤ 1 := by
    have hx' := hT (mem_image_of_mem g hx.1)
    have hc : coords (c.symm x) = g x := by simp [c]
    rw [← hc, BingTransverseCube.coords_mem_cube_iff, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs] at hx'
    exact (le_abs_self _).trans hx'.2
  rw [eq]
  exact exists_compressed_tube_axis c H pc hW hX (eq ▸ hAxis) low hε

/-- Pointwise guard preservation keeps every boundary inverse radius and
every other condition that only depends on the inverse values there. -/
theorem guard_inverse_eq {X : Set E} (H h : E ≃ₜ E) (fixed : EqOn h.symm id X) :
    EqOn (H.trans h).symm H.symm X := by
  intro p hp
  change H.symm (h.symm p) = H.symm p
  exact congrArg H.symm (fixed hp)

/-- The chart's root sphere still has the same physical image. -/
theorem root_image_eq {A T : Set E} (H h : E ≃ₜ E) (hA : H '' A = T)
    (fixed : EqOn h id T) : (H.trans h) '' A = T := by
  change (h ∘ H) '' A = T
  rw [image_comp, hA, fixed.image_eq_self]

end RauzyN4.BingLocalizedAxisCompression

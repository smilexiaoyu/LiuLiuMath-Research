import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

noncomputable section

open Set Metric Bornology

namespace RauzyN4

set_option autoImplicit false
set_option Elab.async false

private theorem exists_diameter_thickening {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {ε : ℝ} (hS : IsBounded S) (hε : diam S < ε) :
    ∃ d > 0, IsBounded (thickening d S) ∧ diam (thickening d S) < ε := by
  let d := (ε - diam S) / 3
  have hd : 0 < d := by dsimp [d]; linarith
  refine ⟨d, hd, hS.thickening, (diam_thickening_le S hd.le).trans_lt ?_⟩
  dsimp [d]
  linarith

/-- The two strict diameter budgets on a compact set are equivalent to the same budgets on
one open thickening inside a prescribed open neighborhood. Both images of the thickening
are bounded, so every smaller subset inherits the diameter bounds. -/
theorem transverseFiberBudget_iff
    {M X Y : Type*} [PseudoMetricSpace M] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F U : Set M} {G : M → X} {J : M → Y} {ε : ℝ}
    (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U)
    (hG : Continuous G) (hJ : Continuous J) :
    diam (G '' F) < ε ∧ diam (J '' F) < ε ↔
      ∃ w > 0, thickening w F ⊆ U ∧
        IsBounded (G '' thickening w F) ∧ IsBounded (J '' thickening w F) ∧
        diam (G '' thickening w F) < ε ∧ diam (J '' thickening w F) < ε := by
  constructor
  · rintro ⟨hg, hj⟩
    obtain ⟨a, ha, haB, haD⟩ := exists_diameter_thickening (hF.image hG).isBounded hg
    obtain ⟨b, hb, hbB, hbD⟩ := exists_diameter_thickening (hF.image hJ).isBounded hj
    let V := U ∩ (G ⁻¹' thickening a (G '' F) ∩ J ⁻¹' thickening b (J '' F))
    have hV : IsOpen V :=
      hU.inter ((isOpen_thickening.preimage hG).inter (isOpen_thickening.preimage hJ))
    have hFV : F ⊆ V := fun x hx =>
      ⟨hFU hx, self_subset_thickening ha _ (mem_image_of_mem G hx),
        self_subset_thickening hb _ (mem_image_of_mem J hx)⟩
    obtain ⟨w, hw, hwV⟩ := hF.exists_thickening_subset_open hV hFV
    have hgw : G '' thickening w F ⊆ thickening a (G '' F) :=
      Set.image_subset_iff.mpr fun x hx => (hwV hx).2.1
    have hjw : J '' thickening w F ⊆ thickening b (J '' F) :=
      Set.image_subset_iff.mpr fun x hx => (hwV hx).2.2
    exact ⟨w, hw, fun x hx => (hwV hx).1, haB.subset hgw, hbB.subset hjw,
      (diam_mono hgw haB).trans_lt haD, (diam_mono hjw hbB).trans_lt hbD⟩
  · rintro ⟨w, hw, _, hgB, hjB, hg, hj⟩
    have hsub := self_subset_thickening hw F
    exact ⟨(diam_mono (image_mono hsub) hgB).trans_lt hg,
      (diam_mono (image_mono hsub) hjB).trans_lt hj⟩

namespace BingTransverseFiberBudget

/-- The closed model interval connecting the two levels on the central axis. -/
def fiber (s t : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  ({0} : Set (ℝ × ℝ)) ×ˢ Icc s t

/-- The union box of the two adjacent half boxes. One radius bounds the transverse width
and both longitudinal buffers. -/
def bufferedBox (r s t : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  closedBall (0 : ℝ × ℝ) r ×ˢ Icc (s - r) (t + r)

theorem fiber_compact (s t : ℝ) : IsCompact (fiber s t) :=
  isCompact_singleton.prod isCompact_Icc

theorem fiber_subset_buffered_box {s t r : ℝ} (hr : 0 ≤ r) :
    fiber s t ⊆ bufferedBox r s t := by
  intro x hx
  change x.1 ∈ ({0} : Set (ℝ × ℝ)) ∧ x.2 ∈ Icc s t at hx
  obtain ⟨hx₁, hx₂⟩ := hx
  change x.1 ∈ closedBall (0 : ℝ × ℝ) r ∧ x.2 ∈ Icc (s - r) (t + r)
  refine ⟨?_, (sub_le_self s hr).trans hx₂.1, hx₂.2.trans (le_add_of_nonneg_right hr)⟩
  rw [Set.mem_singleton_iff.mp hx₁]
  exact mem_closedBall_self hr

/-- Clamp the height to the central interval. The product metric bounds the distance to
this point of the fiber by the same radius that bounds the whole box. -/
theorem buffered_box_subset_fiber_thickening {s t r w : ℝ}
    (hst : s ≤ t) (hr : 0 ≤ r) (hrw : r < w) :
    bufferedBox r s t ⊆ thickening w (fiber s t) := by
  rintro ⟨p, z⟩ hx
  change p ∈ closedBall (0 : ℝ × ℝ) r ∧ z ∈ Icc (s - r) (t + r) at hx
  let u := max s (min t z)
  have hu : u ∈ Icc s t :=
    ⟨le_max_left _ _, max_le hst (min_le_left _ _)⟩
  have hlo : z - r ≤ u := by
    dsimp [u]
    exact (le_min (by linarith [hx.2.2]) (sub_le_self z hr)).trans (le_max_right _ _)
  have hhi : u ≤ z + r := by
    dsimp [u]
    exact max_le (by linarith [hx.2.1])
      ((min_le_right t z).trans (le_add_of_nonneg_right hr))
  have hz : dist z u ≤ r := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  apply mem_thickening_iff.mpr
  refine ⟨(0, u), ⟨mem_singleton _, hu⟩, ?_⟩
  rw [Prod.dist_eq]
  exact (max_le (mem_closedBall.mp hx.1) hz).trans_lt hrw

/-- A compact physical cell containing the whole fiber pays at least the two diameters of
that fiber. The inverse is evaluated in the same ambient chart on both sets. -/
theorem cell_diameter_floors {E : Type*} [PseudoMetricSpace E] (H : E ≃ₜ E)
    {F C : Set E} (hFC : F ⊆ C) (hC : IsCompact C) :
    diam F ≤ diam C ∧ diam (H.symm '' F) ≤ diam (H.symm '' C) :=
  ⟨diam_mono hFC hC.isBounded,
    diam_mono (image_mono hFC) (hC.image H.symm.continuous).isBounded⟩

/-- For any actual chart map, the full closed fiber fits the strict forward and inverse
budgets precisely when all closed boxes of sufficiently small positive width and buffers
fit both budgets. Each adjacent half box inherits these bounds by containment. -/
theorem buffered_box_budget_iff {E : Type*} [PseudoMetricSpace E]
    (G : ((ℝ × ℝ) × ℝ) → E) (H : E ≃ₜ E) (hG : Continuous G)
    {U : Set ((ℝ × ℝ) × ℝ)} {s t ε : ℝ} (hst : s ≤ t)
    (hU : IsOpen U) (hFU : fiber s t ⊆ U) :
    diam (G '' fiber s t) < ε ∧ diam (H.symm '' (G '' fiber s t)) < ε ↔
      ∃ w > 0, ∀ r, 0 < r → r < w →
        bufferedBox r s t ⊆ U ∧
          diam (G '' bufferedBox r s t) < ε ∧
          diam (H.symm '' (G '' bufferedBox r s t)) < ε := by
  constructor
  · intro h
    have hJ := H.symm.continuous.comp hG
    obtain ⟨w, hw, hwU, hgB, hjB, hgw, hjw⟩ :=
      (transverseFiberBudget_iff (fiber_compact s t) hU hFU hG hJ).mp
        ⟨h.1, by simpa only [Set.image_comp] using h.2⟩
    refine ⟨w, hw, fun r hr hrw => ?_⟩
    have hsub := buffered_box_subset_fiber_thickening hst hr.le hrw
    refine ⟨hsub.trans hwU, (diam_mono (image_mono hsub) hgB).trans_lt hgw, ?_⟩
    simpa only [Set.image_comp] using (diam_mono (image_mono hsub) hjB).trans_lt hjw
  · rintro ⟨w, hw, hb⟩
    have hr : 0 < w / 2 := half_pos hw
    have hbox := hb (w / 2) hr (half_lt_self hw)
    have hcompact : IsCompact (bufferedBox (w / 2) s t) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    have hfloors := cell_diameter_floors H (F := G '' fiber s t)
      (image_mono (fiber_subset_buffered_box (s := s) (t := t) hr.le)) (hcompact.image hG)
    exact ⟨hfloors.1.trans_lt hbox.2.1, hfloors.2.trans_lt hbox.2.2⟩

end BingTransverseFiberBudget
end RauzyN4

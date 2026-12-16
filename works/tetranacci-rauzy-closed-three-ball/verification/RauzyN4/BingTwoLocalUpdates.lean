import RauzyN4.BingSupportedTwoCaps
import RauzyN4.BingPhysicalTransversePair

noncomputable section
open Set Metric Bornology Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingTwoLocalUpdates

open BingRadialSuccessor (E)
open BingTransversePrismPair (Space mark cell face level disk rim)
open BingTransverseFiberBudget (fiber bufferedBox)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- The uniform displacement of two whole ambient coordinate maps. -/
def drift (F G : E ≃ₜ E) : ℝ := ⨆ z : E, dist (G z) (F z)

/-- The open set is invariant under both directions of a supported move. -/
private theorem invariant {U : Set E} (h : E ≃ₜ E) (fix : EqOn h id Uᶜ) :
    h '' U = U ∧ h.symm '' U = U ∧ EqOn h.symm id Uᶜ := by
  have invFix : EqOn h.symm id Uᶜ := by
    intro z hz
    apply h.injective
    exact (h.apply_symm_apply z).trans (fix hz).symm
  have fwd := fix.image_eq.trans (image_id _)
  have back := invFix.image_eq.trans (image_id _)
  rw [h.image_compl] at fwd
  rw [h.symm.image_compl] at back
  exact ⟨compl_inj_iff.mp fwd,compl_inj_iff.mp back,invFix⟩

private theorem one_payment (H h : E ≃ₜ E) {U : Set E} (fix : EqOn h id Uᶜ)
    (bU : IsBounded U) (bV : IsBounded (H.symm '' U)) :
    (H.trans h).symm '' U = H.symm '' U ∧
      (∀ z, dist ((H.trans h) z) (H z) ≤ diam U) ∧
      (∀ z, dist ((H.trans h).symm z) (H.symm z) ≤ diam (H.symm '' U)) := by
  obtain ⟨fwd,back,invFix⟩ := invariant h fix
  refine ⟨?_,?_,?_⟩
  · change (H.symm ∘ h.symm) '' U = _
    rw [image_comp,back]
  · intro z
    change dist (h (H z)) (H z) ≤ _
    by_cases hz : H z ∈ U
    · exact dist_le_diam_of_mem bU (fwd.subset (mem_image_of_mem h hz)) hz
    · rw [fix hz]
      simpa using (diam_nonneg (s := U))
  · intro z
    change dist (H.symm (h.symm z)) (H.symm z) ≤ _
    by_cases hz : z ∈ U
    · exact dist_le_diam_of_mem bV (mem_image_of_mem H.symm (back.subset (mem_image_of_mem h.symm hz)))
        (mem_image_of_mem H.symm hz)
    · rw [invFix hz]
      simpa using (diam_nonneg (s := H.symm '' U))

/-- Both inverse payments use the image under the actual incoming inverse.
The supremum is over the entire ambient space at each of the four comparisons. -/
structure Payment (H h k : E ≃ₜ E) (U : Set E) (ε : ℝ) : Prop where
  inverse_window : (H.trans h).symm '' U = H.symm '' U
  final_inverse_window : ((H.trans h).trans k).symm '' U = H.symm '' U
  forward_first : ∀ z, dist ((H.trans h) z) (H z) ≤ diam U
  backward_first : ∀ z, dist ((H.trans h).symm z) (H.symm z) ≤ diam (H.symm '' U)
  forward_second : ∀ z, dist (((H.trans h).trans k) z) ((H.trans h) z) ≤ diam U
  backward_second : ∀ z, dist (((H.trans h).trans k).symm z) ((H.trans h).symm z) ≤ diam (H.symm '' U)
  total : drift H (H.trans h) + drift H.symm (H.trans h).symm +
    drift (H.trans h) ((H.trans h).trans k) +
    drift (H.trans h).symm ((H.trans h).trans k).symm < ε

theorem payment_of_support (H h k : E ≃ₜ E) {U : Set E} {ε : ℝ}
    (fh : EqOn h id Uᶜ) (fk : EqOn k id Uᶜ)
    (bU : IsBounded U) (bV : IsBounded (H.symm '' U))
    (dU : diam U < ε/4) (dV : diam (H.symm '' U) < ε/4) : Payment H h k U ε := by
  obtain ⟨eq,h₁,h₂⟩ := one_payment H h fh bU bV
  have bounded : IsBounded ((H.trans h).symm '' U) := eq.symm ▸ bV
  obtain ⟨eq',h₃,h₄⟩ := one_payment (H.trans h) k fk bU bounded
  rw [eq] at h₄
  have bound {J K : E ≃ₜ E} {d : ℝ} (h : ∀ z, dist (K z) (J z) ≤ d) : drift J K ≤ d :=
    ciSup_le h
  refine ⟨eq,eq'.trans eq,h₁,h₂,h₃,h₄,?_⟩
  linarith [bound h₁,bound h₂,bound h₃,bound h₄]

/-- Exact forward and inverse images of one whole local set. -/
structure Carries (h : E ≃ₜ E) (X Y : Set E) : Prop where
  forward : h '' X = Y
  backward : h.symm '' Y = X

theorem Carries.trans {h k : E ≃ₜ E} {X Y Z : Set E} (a : Carries h X Y) (b : Carries k Y Z) :
    Carries (h.trans k) X Z := by
  constructor
  · change (k ∘ h) '' X = _
    rw [image_comp,a.forward,b.forward]
  · change (h.symm ∘ k.symm) '' Z = _
    rw [image_comp,b.backward,a.backward]

/-- Two actual overlapping changes of coordinates with one positive width and
a common nonfixed physical point. -/
structure Updates (G : Space ≃ₜ E) (H h k : E ≃ₜ E) (U : Set E) (r ε : ℝ) : Prop where
  first : BingSupportedTwoCaps.Supported G U r 1 (3/2) h
  second : BingSupportedTwoCaps.Supported G U r (3/2) 2 k
  cells_in : ∀ i, BingPhysicalTransversePair.boxCell G i r ⊆ U
  nonfixed : h (G (mark (3/2))) ≠ G (mark (3/2)) ∧
    k (G (mark (3/2))) ≠ G (mark (3/2))
  composite_mark : (h.trans k) (G (mark 1)) = G (mark 2)
  payment : Payment H h k U ε

/-- The two nonfixed loci share a physical open ball about the interior
axis mark: both maps move every point of this ball. -/
theorem Updates.overlap_ball {G : Space ≃ₜ E} {H h k : E ≃ₜ E} {U : Set E} {r ε : ℝ}
    (steps : Updates G H h k U r ε) (op : IsOpen U) :
    ∃ ρ > 0, ball (G (mark (3/2))) ρ ⊆ U ∩ {z | h z ≠ z ∧ k z ≠ z} := by
  have center : G (mark (3/2)) ∈ U := by
    by_contra hn
    exact steps.nonfixed.1 (steps.first.fixed hn)
  have moved : IsOpen {z : E | h z ≠ z ∧ k z ≠ z} :=
    (isOpen_ne_fun h.continuous continuous_id).inter (isOpen_ne_fun k.continuous continuous_id)
  exact Metric.isOpen_iff.mp (op.inter moved) _ ⟨center,steps.nonfixed⟩

theorem Updates.complete_disks {G : Space ≃ₜ E} {H h k : E ≃ₜ E} {U : Set E} {r ε : ℝ}
    (steps : Updates G H h k U r ε) (i : Bool) :
    Carries (h.trans k) (G '' disk i r 1) (G '' disk i r 2) ∧
      Carries (h.trans k) (G '' (face r (1-r) (2+r) ∩ level 1))
        (G '' (face r (1-r) (2+r) ∩ level 2)) :=
  ⟨Carries.trans ⟨steps.first.disk_to i,steps.first.disk_from i⟩
      ⟨steps.second.disk_to i,steps.second.disk_from i⟩,
    Carries.trans ⟨steps.first.face_trace_to,steps.first.face_trace_from⟩
      ⟨steps.second.face_trace_to,steps.second.face_trace_from⟩⟩

/-- Every sufficiently narrow positive width works for both updates and their
composition, with the same physical and inverse budget windows. -/
theorem exists_two_updates (G : Space ≃ₜ E) (H : E ≃ₜ E) (pG : IsPLHomeomorphOn G univ univ)
    {U : Set E} {ε : ℝ} (hU : IsOpen U) (axis : G '' fiber 1 2 ⊆ U)
    (bU : IsBounded U) (bV : IsBounded (H.symm '' U))
    (dU : diam U < ε/4) (dV : diam (H.symm '' U) < ε/4) :
    ∃ w > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) w, ∃ h k : E ≃ₜ E, Updates G H h k U r ε := by
  obtain ⟨w,hw,all⟩ := BingSupportedTwoCaps.exists_supported_two_caps G pG hU axis
  obtain ⟨δ,hδ,fit⟩ := (BingTransverseFiberBudget.fiber_compact 1 2).exists_thickening_subset_open
    (hU.preimage G.continuous) (image_subset_iff.mp axis)
  refine ⟨min w δ,lt_min hw hδ,?_⟩
  intro r hr
  have hrw : r ∈ Ioo (0 : ℝ) w := ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
  have inU : ∀ i, BingPhysicalTransversePair.boxCell G i r ⊆ U := by
    intro i
    apply image_subset_iff.mpr
    exact (BingPhysicalTransversePair.cell_in_box i hr.1.le).trans
      ((BingTransverseFiberBudget.buffered_box_subset_fiber_thickening
        (by norm_num : (1:ℝ) ≤ 2) hr.1.le (hr.2.trans_le (min_le_right _ _))).trans fit)
  obtain ⟨h,first⟩ := all r hrw 1 (3/2) le_rfl (by norm_num) (by norm_num)
  obtain ⟨k,second⟩ := all r hrw (3/2) 2 (by norm_num) (by norm_num) le_rfl
  have inside : (3/2 : ℝ) ∈ Ioo (1-r) (2+r) := ⟨by linarith [hr.1], by linarith [hr.1]⟩
  refine ⟨h,k,first,second,inU,⟨first.moved_on_axis _ inside,second.moved_on_axis _ inside⟩,?_,
    payment_of_support H h k first.fixed second.fixed bU bV dU dV⟩
  change k (h (G (mark 1))) = _
  rw [first.mark_to,second.mark_to]

end RauzyN4.BingTwoLocalUpdates

import RauzyN4.HalfSpaceInwardMotion

/-! Local geometric producer. The compactly supported bump and all half-space
motions are constructed. Points not pushed into the interior remain literally
fixed; this invariant makes finite global composition possible. -/
noncomputable section
open Set Filter Topology Classical
open scoped ContinuousMap unitInterval
namespace RauzyN4.CompletionLocalInwardPush
open CompletionGluing CompletionBoundaryCharts HalfSpaceInwardMotion
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

structure Push {M : Type} [TopologicalSpace M] (U N : Set M) where
  region : Set M
  region_open : IsOpen region
  motion : C(unitInterval × M,M)
  start : ∀ x, motion (0,x) = x
  preserves : ∀ (t : unitInterval) x, x ∈ U → motion (t,x) ∈ U
  fixed_off : ∀ (t : unitInterval) x, x ∉ N → motion (t,x) = x
  stays : ∀ (t : unitInterval) x, x ∈ N → motion (t,x) ∈ N
  interior_or_fixed : ∀ (t : unitInterval) x, motion (t,x) ∈ U ∨ motion (t,x) = x
  pushes_region : ∀ (t : unitInterval) x, 0 < (t : ℝ) → x ∈ region → motion (t,x) ∈ U

/-- Extend a continuous chart formula by identity outside its chart support. -/
theorem continuous_localized_motion {M : Type} [TopologicalSpace M]
    (O : Set M) (hO : IsOpen O) (b : C(M,ℝ)) (hs : tsupport b ⊆ O)
    (F : unitInterval × M → M)
    (hF : ContinuousOn F (Prod.snd ⁻¹' O))
    (hz : ∀ (t : unitInterval) x, x ∈ O → b x = 0 → F (t,x) = x) :
    Continuous (fun p : unitInterval × M => if p.2 ∈ O then F p else p.2) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.2 ∈ O
  · apply (hF.continuousAt ((hO.preimage continuous_snd).mem_nhds hp)).congr_of_eventuallyEq
    filter_upwards [(hO.preimage continuous_snd).mem_nhds hp] with q hq
    exact if_pos hq
  · have hp' : p.2 ∉ tsupport b := fun hh => hp (hs hh)
    have hb : b =ᶠ[𝓝 p.2] 0 := notMem_tsupport_iff_eventuallyEq.mp hp'
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt hb] with q hq
    by_cases hqo : q.2 ∈ O
    · rw [if_pos hqo]
      exact hz q.1 q.2 hqo hq
    · exact if_neg hqo

/-- A C0 boundary chart produces a real local push supported in ANY prescribed
open neighborhood of the boundary point. No collar or local motion is input. -/
theorem local_push_exists {X : Type} [TopologicalSpace X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c)
    (N : Set c.Carrier) (hN : IsOpen N)
    (z : c.Carrier) (hz : z ∉ c.core) (hzN : z ∈ N) :
    ∃ P : Push c.core N, z ∈ P.region := by
  classical
  obtain ⟨e0,hze0,hchart0⟩ := bc z hz
  let e := e0.restrOpen N hN
  have hze : z ∈ e.source := ⟨hze0,hzN⟩
  have hesN : e.source ⊆ N := inter_subset_right
  have hchart : ∀ x ∈ e.source, x ∈ c.core ↔ e x ∈ halfInterior :=
    fun x hx => hchart0 x hx.1
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp e.open_target (e z) (e.map_source hze)
  obtain ⟨q,hq,hqpos⟩ := positive_point_in_ball (e z) hr
  let O : Set c.Carrier := e.source ∩ e ⁻¹' Metric.ball (e z) r
  have hO : IsOpen O := e.isOpen_inter_preimage Metric.isOpen_ball
  have hzO : z ∈ O := ⟨hze,Metric.mem_ball_self hr⟩
  obtain ⟨b,hb1,hbc,hbs,hbr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_singleton hO (singleton_subset_iff.mpr hzO)
  have hbz : b z = 1 := hb1 (mem_singleton z)
  let weight (p : unitInterval × c.Carrier) : unitInterval :=
    ⟨(p.1 : ℝ)*b p.2, mul_nonneg p.1.property.1 (hbr _).1,
      (mul_le_mul_of_nonneg_left (hbr _).2 p.1.property.1).trans (by simpa using p.1.property.2)⟩
  have hweight : Continuous weight :=
    ((continuous_subtype_val.comp continuous_fst).mul (b.continuous.comp continuous_snd)).subtype_mk _
  let F (p : unitInterval × c.Carrier) : c.Carrier := e.symm (blend q (weight p) (e p.2))
  have hblendtarget (p : unitInterval × c.Carrier) (hp : p.2 ∈ O) :
      blend q (weight p) (e p.2) ∈ e.target := hball (blend_mem_ball q (e p.2) (e z) hq hp.2 _)
  have hF : ContinuousOn F (Prod.snd ⁻¹' O) := by
    apply e.continuousOn_symm.comp
    · exact (blend_continuous q).continuousOn.comp
        (hweight.continuousOn.prodMk
          (e.continuousOn.comp continuous_snd.continuousOn (fun p hp => hp.1)))
        (fun _ _ => mem_univ _)
    · exact hblendtarget
  have hzero (t : unitInterval) (x : c.Carrier) (hx : x ∈ O) (hb : b x = 0) : F (t,x) = x := by
    have hw : weight (t,x) = 0 := Subtype.ext (by change (t : ℝ)*b x = 0; rw [hb,mul_zero])
    change e.symm (blend q (weight (t,x)) (e x)) = x
    rw [hw,blend_zero]
    exact e.left_inv hx.1
  let H : C(unitInterval × c.Carrier,c.Carrier) :=
    ⟨fun p => if p.2 ∈ O then F p else p.2,
      by
        apply (continuous_localized_motion O hO b hbs F hF hzero).congr
        intro p
        by_cases hp : p.2 ∈ O <;> simp only [hp,ite_true,ite_false]⟩
  have hpositive (t : unitInterval) (x : c.Carrier) (hx : x ∈ O)
      (hw : 0 < (weight (t,x) : ℝ)) : H (t,x) ∈ c.core := by
    change (if x ∈ O then F (t,x) else x) ∈ c.core
    rw [if_pos hx]
    apply (hchart _ (e.map_target (hblendtarget (t,x) hx))).mpr
    change e (e.symm (blend q (weight (t,x)) (e x))) ∈ halfInterior
    rw [e.right_inv (hblendtarget (t,x) hx)]
    exact blend_positive q hqpos _ hw _
  refine ⟨{
    region := {x | 0 < b x}
    region_open := isOpen_lt continuous_const b.continuous
    motion := H
    start := ?_
    preserves := ?_
    fixed_off := ?_
    stays := ?_
    interior_or_fixed := ?_
    pushes_region := ?_ },hbz ▸ zero_lt_one⟩
  · intro x
    by_cases hx : x ∈ O
    · change (if x ∈ O then F (0,x) else x) = x
      rw [if_pos hx]
      change e.symm (blend q (weight (0,x)) (e x)) = x
      have hw : weight (0,x) = 0 := Subtype.ext (zero_mul _)
      rw [hw,blend_zero]
      exact e.left_inv hx.1
    · exact if_neg hx
  · intro t x hxcore
    by_cases hx : x ∈ O
    · change (if x ∈ O then F (t,x) else x) ∈ c.core
      rw [if_pos hx]
      apply (hchart _ (e.map_target (hblendtarget (t,x) hx))).mpr
      change e (e.symm (blend q (weight (t,x)) (e x))) ∈ halfInterior
      rw [e.right_inv (hblendtarget (t,x) hx)]
      exact blend_interior q hqpos _ _ ((hchart x hx.1).mp hxcore)
    · simpa only [H,ContinuousMap.coe_mk,if_neg hx] using hxcore
  · intro t x hxN
    exact if_neg (fun hx : x ∈ O => hxN (hesN hx.1))
  · intro t x hxN
    by_cases hx : x ∈ O
    · change (if x ∈ O then F (t,x) else x) ∈ N
      rw [if_pos hx]
      exact hesN (e.map_target (hblendtarget (t,x) hx))
    · simpa only [H,ContinuousMap.coe_mk,if_neg hx] using hxN
  · intro t x
    by_cases hx : x ∈ O
    · by_cases hw : 0 < (weight (t,x) : ℝ)
      · exact Or.inl (hpositive t x hx hw)
      · right
        have he : weight (t,x) = 0 :=
          Subtype.ext (le_antisymm (le_of_not_gt hw) (weight (t,x)).property.1)
        change (if x ∈ O then F (t,x) else x) = x
        rw [if_pos hx]
        change e.symm (blend q (weight (t,x)) (e x)) = x
        rw [he,blend_zero]
        exact e.left_inv hx.1
    · exact Or.inr (if_neg hx)
  · intro t x ht hx
    have hs : x ∈ tsupport b := subset_closure (show x ∈ Function.support b from ne_of_gt hx)
    exact hpositive t x (hbs hs) (mul_pos ht hx)

end RauzyN4.CompletionLocalInwardPush
